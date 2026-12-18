import CanopySites

/-! Generate all ordered pairs of outputs, all products and all
function spaces from elementary observations at a socket. The two
arguments can come from the same port or from different ports. -/

namespace Canopy
noncomputable section

abbrev Sensor.{u,v} (A : Type u) (B : Type v) := A → A → B

def combinations.{u,v} {A : Type u} {B : Type v}
    (s : List (Sensor A B)) (op : B → B → B) : List (Sensor A B) :=
  let pairs := cross s s
  (pairs.map fun (f,g) x y => op (f x y) (g x y)) ++
  (pairs.map fun (f,g) x y => op (f x y) (g y x))

def singles.{u} : List (Sensor Socket.{u} Datum.{u}) :=
  [fun x _ => x.current,
   fun x _ => box (x.link.2 x.current.2),
   fun x _ => box x.link.2,
   fun x _ => box x.memory,
   fun x _ => box (x.current.2 :: x.memory),
   fun x _ => box ([] : List x.free),
   fun x _ => box (fun _ : x.current.1 => x.current.2)]

def readings.{u} : List (Sensor Socket.{u} Datum.{u}) :=
  singles ++ combinations singles.{u} (fun (x y : Datum.{u}) => box.{u} (x.2,y.2))

def channels.{u} : List (Sensor Socket.{u} (Type u)) :=
  [fun x _ => x.current.1, fun x _ => x.link.1, fun x _ => x.free]

def spaces.{u} : List (Sensor Socket.{u} (Type u)) :=
  channels ++ (channels.map fun f x y => List (f x y)) ++
  combinations channels Prod ++ combinations channels (fun a b => a → b)

def direct.{u} (a : Datum.{u} → Message) (b : Datum.{u+1} → Message) :
    List (Sensor Socket.{u} Message) :=
  (readings.map fun f x y => a (f x y)) ++
  (spaces.map fun f x y => b (box (f x y))) ++
  (readings.map fun f x y => b (box (f x y)))

def lifted.{u,v} (a : Datum.{max u v} → Message) (b : Datum.{max u v+1} → Message) :
    List (Sensor Socket.{u} Message) :=
  (spaces.map fun f x y => b (box (ULift.{v} (f x y)))) ++
  (readings.map fun f x y => a (box (ULift.up.{v} (f x y).2)))

def fromSocket.{u} (f : UnitPort → Socket.{u}) (s : List (Sensor Socket.{u} Message)) :
    List (Sensor UnitPort Message) := s.map fun g x y => g (f x) (f y)

def wire₀ (x : Datum.{0}) := send (bin 0 x)
def wire₁ (x : Datum.{1}) := send (bin 1 x)
def wire₂ (x : Datum.{2}) := send (bin 2 x)
def wire₃ (x : Datum.{3}) := send (bin 3 x)
def wire₄ (x : Datum.{4}) := send (4,x)

def fixtures :=
  [wire₀ (box ()), wire₀ (box false), wire₀ (box true),
   wire₀ (box True), wire₀ (box False),wire₁ (box Prop),
   wire₁ (box Unit),wire₁ (box Bool),wire₁ (box Nat),wire₁ (box Int),
   wire₂ (box Datum.{0}), wire₂ (box Type), wire₃ (box Datum.{1}),
   wire₃ (box (Type 1)), wire₄ (box Datum.{2}), wire₄ (box (Type 2))]

def arithmetic : List (Sensor Nat Nat) :=
  [fun i _ => i, fun _ j => j, fun _ _ => 0,
   Nat.add,Nat.sub,Nat.mul,Nat.div,Nat.mod,Nat.pow,min,max]

def numeric : List (Sensor UnitPort Message) :=
  (arithmetic ++ arithmetic.map (fun (f : Sensor Nat Nat) i j => f i j + 1) : List (Sensor Nat Nat)).map
    fun (f : Sensor Nat Nat) x y => number (f x.counter y.counter)

def localSensors : List (Sensor UnitPort Message) :=
  [fun x _ => x.message, fun x y => tie x.message y.message] ++
  numeric ++ fixtures.map (fun m _ _ => m)

open UnitPort

def panelSensors : List (List (Sensor UnitPort Message)) :=
  [localSensors,
   fromSocket low (direct wire₀ wire₁),
   fromSocket low (lifted.{0,0} wire₀ wire₁),
   fromSocket low (lifted.{0,1} wire₁ wire₂),
   fromSocket low (lifted.{0,2} wire₂ wire₃),
   fromSocket low (lifted.{0,3} wire₃ wire₄),
   fromSocket middle (direct wire₁ wire₂),
   fromSocket middle (lifted.{1,1} wire₁ wire₂),
   fromSocket middle (lifted.{1,2} wire₂ wire₃),
   fromSocket middle (lifted.{1,3} wire₃ wire₄),
   fromSocket high (direct wire₂ wire₃),
   fromSocket high (lifted.{2,2} wire₂ wire₃),
   fromSocket high (lifted.{2,3} wire₃ wire₄),
   fromSocket top (direct wire₃ wire₄),
   fromSocket top (lifted.{3,3} wire₃ wire₄)]

end
end Canopy
