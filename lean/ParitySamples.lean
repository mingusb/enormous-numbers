import ParityKeys

/-! The inputs to an elementary measurement are two parallel
channels in each of four universes. A channel records a typed
function with a current argument and a history of arguments. -/

namespace Parity
open Classical
noncomputable section

structure Channel.{i} where
  src : Type i
  dst : Type i
  atNow : src
  earlier : List src
  arrow : src → dst
  extra : Type i

abbrev Stereo.{i} := Bool → Channel.{i}

structure Sample where
  key : Bool → Key
  count : Bool → Nat
  u : Stereo.{0}
  v : Stereo.{1}
  w : Stereo.{2}
  z : Stereo.{3}

abbrev Probe := Sample → Key

def readout.{i} (x y : Channel.{i}) : List Data.{i} :=
  [box x.atNow,box (x.arrow x.atNow),box x.arrow,box (fun _ : x.src => x.atNow),
   box x.earlier,box (x.atNow :: x.earlier),box ([] : List x.extra),
   box (x.atNow,y.atNow),box (x.arrow x.atNow,y.atNow)]

def diagram.{i} (x y : Channel.{i}) : List (Type i) :=
  [x.src,x.dst,x.extra,List x.extra,x.extra × y.extra,x.extra → y.extra,x.src → y.dst]

def vectors.{i} (a : Stereo.{i}) :=
  readout (a false) (a true) ++ readout (a true) (a false)

def scalars.{i} (a : Stereo.{i}) :=
  diagram (a false) (a true) ++ diagram (a true) (a false)

def observations.{i} (f : Data.{i} → Key) (g : Type i → Key) (d : Data.{i} → Key)
    (a : Stereo.{i}) : List Key :=
  (vectors a).map f ++ (vectors a).map d ++ (scalars a).map g

def raised.{i,j} (f : Data.{max i j} → Key) (g : Type (max i j) → Key)
    (a : Stereo.{i}) : List Key :=
  (scalars a).map (fun b => g (ULift.{j} b)) ++
  (vectors a).map (fun x => f (box (ULift.up.{j} x.2)))

def ty0 (A : Type) := t1 (box A)
def ty1 (A : Type 1) := t2 (box A)
def ty2 (A : Type 2) := t3 (box A)
def ty3 (A : Type 3) := t4 A

def basis (s : Sample) : List Key :=
  let x := s.count false
  let y := s.count true
  [s.key false,s.key true] ++ [0,1,x,y,x+1,y+1,x+y,x*y,x-y,y-x,x^y,y^x,x/y,y/x,x%y,y%x].map natKey ++
  [t0 (box ()),t0 (box false),t0 (box true),t0 (box False),t0 (box True),
   ty0 Unit,ty0 Nat,ty0 Bool,ty0 Prop,ty0 Int,ty1 Type,ty2 (Type 1),ty3 (Type 2),
   ty1 Data.{0},ty2 Data.{1},ty3 Data.{2}]

def probes {A : Type u} (read : A → List Key) (n : Nat) (k : Sample → A) :=
  (List.range n).map fun i s => ((read (k s))[i]?).getD (natKey 0)

def instruments :=
  probes basis 34 (fun s => s) ++
  probes (observations t0 ty0 (fun x => t1 (box x))) 50 Sample.u ++
  probes (observations t1 ty1 (fun x => t2 (box x))) 50 Sample.v ++
  probes (observations t2 ty2 (fun x => t3 (box x))) 50 Sample.w ++
  probes (observations t3 ty3 t4) 50 Sample.z ++
  probes (raised.{0,0} t0 ty0) 32 Sample.u ++
  probes (raised.{0,1} t1 ty1) 32 Sample.u ++
  probes (raised.{1,1} t1 ty1) 32 Sample.v ++
  probes (raised.{0,2} t2 ty2) 32 Sample.u ++
  probes (raised.{1,2} t2 ty2) 32 Sample.v ++
  probes (raised.{2,2} t2 ty2) 32 Sample.w ++
  probes (raised.{0,3} t3 ty3) 32 Sample.u ++
  probes (raised.{1,3} t3 ty3) 32 Sample.v ++
  probes (raised.{2,3} t3 ty3) 32 Sample.w ++
  probes (raised.{3,3} t3 ty3) 32 Sample.z

end
end Parity
