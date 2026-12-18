import CanopyDescent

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
