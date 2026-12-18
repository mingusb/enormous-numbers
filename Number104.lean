import Init

/- Record 104. Definition only. The comparison proofs live in lean/Standalone.lean. -/

/- CanopyWalk.lean -/
/-! A countably branching well-founded tree.
The first child fixes the length of a finite traversal. Within the
traversal the whole return from one child goes to the next. -/

namespace Canopy
noncomputable section

inductive Tree where
  | tip
  | fork (branch : Nat → Tree)

abbrev Scale := Nat → Nat

def batch (g : Nat → Scale) (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => g k (batch g n k)

def visit (g : Nat → Scale) (n : Nat) :=
  2 ^ (batch g n (g 0 n) + 1)

def run (b : Scale) : Tree → Scale :=
  Tree.rec (motive := fun _ => Scale) b (fun _ r => visit r)

end
end Canopy

/- CanopyNetwork.lean -/
/-! Networks on a bank of wires with a lane at each finite type.
Every lane has countably many ports. A switch can forget one port
at any level. Its input may then be replaced by an arbitrary value
of the appropriate type, including an entire function. -/

namespace Canopy
open Classical
noncomputable section

def Lane : Nat → Type
  | 0 => Nat
  | n+1 => Lane n → Lane n

abbrev Frame := (d : Nat) → Nat → Lane d

def blank : (d : Nat) → Lane d
  | 0 => (0 : Nat)
  | d+1 => fun _ => blank d

def initial (p x y : Nat) : Frame
  | 0 => fun | 0 => p | 1 => x | 2 => y | _ => (0 : Nat)
  | d+1 => fun _ => blank (d+1)

def setPort (s : Frame) (d i : Nat) (v : Lane d) : Frame :=
  fun k j => if h : d = k then if j = i then h ▸ v else s k j else s k j

abbrev natWire (s : Frame) (i : Nat) : Nat := s 0 i

inductive Net where
  | equal (d i j : Nat)
  | apply (d f i j : Nat)
  | after (i j : Nat)
  | sum (i j k : Nat)
  | product (i j k : Nat)
  | probe (i j : Nat)
  | deny (p q : Net)
  | hide (d i : Nat) (p : Net)
  | access (d i j k : Nat) (p : Net)

def signal (u : Scale) : Net → Frame → Prop
  | .equal d i j, s => s d i = s d j
  | .apply d f i j, s => s (d+1) f (s d i) = s d j
  | .after i j, s => natWire s i + 1 = natWire s j
  | .sum i j k, s => natWire s i + natWire s j = natWire s k
  | .product i j k, s => natWire s i * natWire s j = natWire s k
  | .probe i j, s => u (natWire s i) = natWire s j
  | .deny p q, s => ¬ (signal u p s ∧ signal u q s)
  | .hide d i p, s => ∃ v, signal u p (setPort s d i v)
  | .access d i j k p, s =>
      Acc (fun y x => signal u p (setPort (setPort s d i x) d j y)) (s d k)

abbrev Edge := Nat → Nat → Prop

def edges (u : Scale) (q : Net) (p : Nat) : Edge :=
  fun y x => signal u q (initial p x y)

end
end Canopy

/- CanopyPorts.lean -/
/-! A fixed address for every finite network. Two numbers are
packed in disjoint intervals between consecutive squares. -/

namespace Canopy
open Classical
noncomputable section

def pack (i j : Nat) := (i+j)*(i+j)+i

def port : Net → Nat
  | .equal d i j => pack 0 (pack d (pack i j))
  | .apply d f i j => pack 1 (pack d (pack f (pack i j)))
  | .after i j => pack 2 (pack i j)
  | .sum i j k => pack 3 (pack i (pack j k))
  | .product i j k => pack 4 (pack i (pack j k))
  | .probe i j => pack 5 (pack i j)
  | .deny p q => pack 6 (pack (port p) (port q))
  | .hide d i p => pack 7 (pack d (pack i (port p)))
  | .access d i j k p => pack 8 (pack d (pack i (pack j (pack k (port p)))))

def plug (e : Nat) : Net :=
  if h : ∃ q, port q = e then choose h else .after 1 2

end
end Canopy

/- CanopyDescent.lean -/
/-! Turn one network into an entire branching descent. Each
accessible point contributes its full predecessor tree. At a fork
the possible step from x to x+1 has priority. Every other edge is
present too, including ones a finite traversal never gets to see. -/

namespace Canopy
open Classical
noncomputable section

def ahead {α : Type} (a : α) (s : Nat → α) : Nat → α
  | 0 => a
  | i+1 => s i

def chosen (x : Nat) := ahead (x+1) id

def unfoldAt {r : Edge} {x : Nat} (a : Acc r x) : Tree :=
  Acc.rec (motive := fun _ _ => Tree) (fun y _ f => .fork fun i =>
    if h : r (chosen y i) y then f (chosen y i) h else .tip) a

def descend (r : Edge) (x : Nat) : Tree :=
  if a : Acc r x then unfoldAt a else .tip

def forest (u : Scale) (e : Nat) : Tree :=
  .fork fun p => .fork (descend (edges u (plug e) p))

def reflect (b : Scale) (t : Tree) : Tree :=
  .fork (ahead t (forest (run b t)))

end
end Canopy

/- CanopyElevation.lean -/
/-! The type of the progressing objects is itself a parameter.
An operation at one level is a single argument at the next.
Pointwise branching joins a countable family at every level. -/

namespace Canopy
noncomputable section

def Tier : Nat → Type
  | 0 => Tree
  | n+1 => Tier n → Tier n

def fan : (d : Nat) → (Nat → Tier d) → Tier d
  | 0, s => Tree.fork s
  | d+1, s => fun x => fan d (fun i => s i x)

def idle : (d : Nat) → Tier d
  | 0 => Tree.tip
  | _+1 => id

def gauge : (d : Nat) → Tier d → Tree
  | 0, t => t
  | d+1, f => gauge d (f (idle d))

def march (d : Nat) (f : Tier (d+1)) (x : Tier d) (t : Tree) : Tier d :=
  Tree.rec (motive := fun _ => Tier d)
    (f x) (fun _ r => f (fan d (ahead x r))) t

def orbit (d : Nat) (f : Tier (d+1)) (x : Tier d) : Nat → Tier d
  | 0 => f x
  | i+1 =>
    let y := orbit d f x i
    march d f y (gauge d y)

def raise (d : Nat) : Tier (d+2) :=
  fun f x => fan d (orbit d f x)

abbrev Jump := Tree → Tree

def start (u : Jump) : (d : Nat) → Tier (d+1)
  | 0 => u
  | d+1 => raise d

def useAt (u : Jump) (x : Tree) : (d : Nat) → Tier d → Tree
  | 0, t => t
  | 1, f => f x
  | d+2, f => useAt u x (d+1) (f (start u d))

def level (u : Jump) (x : Tree) (d : Nat) :=
  useAt u x (d+1) (start u d)

def crown (u : Jump) (x : Tree) := Tree.fork (level u x)

end
end Canopy

/- CanopyReturn.lean -/
/-! Recursion on a guide tree. Every vertex rebuilds the entire
hierarchy of finite types. Each outgoing branch receives that
hierarchy as its starting rule. A later excursion uses the outcome
of the previous excursion to build its guide. -/

namespace Canopy
noncomputable section

def explore : Tree → Jump → Jump :=
  Tree.rec (motive := fun _ => Jump → Jump) crown
    (fun _ go u =>
      let v := crown u
      crown (fun x => .fork (ahead (v x) (fun i => go i v x))))

def excursion (b : Scale) (t : Tree) : Tree :=
  let guide := crown (reflect b) t
  explore guide (reflect b) guide

def stage (b : Scale) : Nat → Tree
  | 0 => .tip
  | n+1 => excursion b (stage b n)

def atlas (b : Scale) := Tree.fork (stage b)

def core (b : Scale) :=
  explore (atlas b) (excursion b) (atlas b)

def finish (b : Scale) := run b (reflect b (core b))

end
end Canopy

/- CanopySoundings.lean -/
/-! A sounding is made on an ordered pair of sites. Each stage
draws directed graphs through the full space of sites, using three
earlier readings to decide each edge. The new reading says whether
all descents starting at the first site are well founded. -/

namespace Canopy
open Classical
noncomputable section

universe u v
variable {X : Type u} {Y : Type v}

def selections : List X → List (List X)
  | [] => [[]]
  | a::s =>
    let tails := selections s
    tails ++ tails.map (a :: ·)

def cross (a : List X) (b : List Y) := a.flatMap fun i => b.map (i,·)

abbrev Gauge (X : Type u) := X → X → Prop
abbrev Panel (X : Type u) := List (Gauge X)
abbrev Reading (X : Type u) := Panel X × Panel X
abbrev Wiring (X : Type u) := List (Reading X × Reading X × Reading X)

def readout (l : Panel X) (x y : X) : Reading X :=
  (l.filter (fun r => decide (r x y)), l.filter (fun r => decide (r y x)))

def cards (l : Panel X) := cross (selections l) (selections l)

def plugs (l : Panel X) :=
  let a := cards l
  cross a (cross a a)

def path (l : Panel X) (c : Wiring X) (x y a b : X) :=
  (readout l x a,readout l a y,readout l a b) ∈ c

def sound (l : Panel X) (c : Wiring X) : Gauge X :=
  fun x y => Acc (path l c x y) x

def survey (l : Panel X) : Nat → Panel X
  | 0 => l
  | k+1 =>
    let r := survey l k
    r ++ (selections (plugs r)).map (sound r)

def tapes (l : Panel X) (s : Nat → X) : List (Nat → Prop) :=
  (selections (cards l)).map fun c i => readout l (s i) (s i) ∈ c

def track (a : Nat → Prop) : Edge := fun y x => y = x+1 ∧ a x

def ignition (s : List (Nat → Prop)) :=
  Tree.fork fun i => descend (track (s[i]?.getD (fun _ => False))) 0

def spark (n : Nat) := 2^(n+1)

def prime (s : List (Nat → Prop)) (n : Nat) :=
  run spark (ignition s) (s.length+n)

end
end Canopy

/- CanopySites.lean -/
/-! A message can be received in *any* algebra with an input
and a binary operation. It must commute with every homomorphism.
Sites have infinitely many channels. A panel samples a finite window. -/

namespace Canopy
noncomputable section

abbrev Datum.{u} := (A : Type u) × A
def box.{u} {A : Type u} (x : A) : Datum.{u} := ⟨A,x⟩

abbrev Mark := Nat × Datum.{4}

structure Algebra where
  space : Type 5
  input : Mark → space
  mix : space → space → space

def respects (f : (a : Algebra) → a.space) :=
  ∀ (a b : Algebra) (h : a.space → b.space),
    (∀ m, h (a.input m) = b.input m) →
    (∀ x y, h (a.mix x y) = b.mix (h x) (h y)) → h (f a) = f b

abbrev Message := { f : (a : Algebra) → a.space // respects f }

def send (m : Mark) : Message :=
  ⟨fun a => a.input m, fun _ _ _ e _ => e m⟩

def tie (u v : Message) : Message :=
  ⟨fun a => a.mix (u.val a) (v.val a), fun a b h e p => by
    rw [p,u.property a b h e p,v.property a b h e p]⟩

def bin.{u} (tag : Nat) (d : Datum.{u}) : Nat × Datum.{max (u+1) 4} :=
  (tag,box (ULift.up.{4} d))

def number (n : Nat) := send (bin 0 (box n))

structure Socket.{u} where
  current : Datum.{u}
  link : (B : Type u) × (current.1 → B)
  memory : List current.1
  free : Type u

def vacant.{u} : Socket.{u} :=
  ⟨box (ULift.up.{u} 0),⟨ULift.{u} Nat,id⟩,[],ULift.{u} Nat⟩

structure UnitPort where
  message : Message
  counter : Nat
  low : Socket.{0}
  middle : Socket.{1}
  high : Socket.{2}
  top : Socket.{3}

def rest : UnitPort := ⟨number 0,0,vacant,vacant,vacant,vacant⟩

structure Site where
  channel : Nat → Message
  circuit : Nat → UnitPort

def station (n : Nat) : Site := ⟨fun _ => number n,fun _ => rest⟩

end
end Canopy

/- CanopySignals.lean -/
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

/- CanopyThreshold.lean -/
/-! There is no fixed window size. From one active channel,
each pass uses the full return of its predecessor as the new
width. There is one round per Boolean function on the window. -/

namespace Canopy
noncomputable section

def window (w : Nat) := List.range w
def duration (w : Nat) := 2 ^ (2 ^ w)

abbrev Tap := Sensor UnitPort Message

def test (i j k : Nat) (f : Tap) : Gauge Site :=
  fun x y => x.channel i = f (y.circuit j) (y.circuit k)

def inputs (w i j : Nat) : Panel Site :=
  [fun x y => x.channel i = y.channel j,
   fun x y => x.circuit i = y.circuit j,
   fun x _ => x.circuit i = rest] ++
  (window w).flatMap fun k =>
    (fun x y => x.channel i = tie (y.channel j) (y.channel k)) ::
      panelSensors.flatten.map (test i j k)

def instruments (w : Nat) : Panel Site :=
  (window w).flatMap fun i => (window w).flatMap (inputs w i)

def spectrum (w : Nat) := tapes (survey (instruments w) (duration w)) station

def fuel : Scale
  | 0 => 1
  | k+1 =>
    let w := fuel k
    prime (spectrum w) w

end
end Canopy

/- CanopyInvestment.lean -/
/-! On the last traversal every subtree supplies a new payment
rule. Before using that rule, perform the whole construction again
with the rule as its leaf value. This recursion decreases along
the guide tree, even though the new trees need not be smaller. -/

namespace Canopy
noncomputable section

def invest (b : Scale) : Tree → Scale :=
  Tree.rec (motive := fun _ => Scale) b
    (fun _ f => visit (fun i => finish (f i)))

def reserve := invest fuel (core fuel)

def value := finish reserve (reserve 0)

end
end Canopy

/- ColorCanopy.lean -/
namespace TreeColors

noncomputable def hundredFourthEntry := Canopy.value

end TreeColors

#check TreeColors.hundredFourthEntry
#print axioms TreeColors.hundredFourthEntry
