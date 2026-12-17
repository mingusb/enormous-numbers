import BinderyPlan

/-! A file is named by the ground energy of three sites. A spin is
a finite ordered rooted tree with a typed label at each vertex.
A sheet of measurements supplies a local penalty for mismatched sites. -/
namespace Bindery
open Classical
noncomputable section

abbrev Sample.{u} := (A : Type u) × A
abbrev unitOf.{u} {A : Type u} (a : A) : Sample.{u} := ⟨A,a⟩

inductive Spin where
  | root (colour : Nat) (label : Sample.{4}) (children : List Spin)

def join : Spin → Spin → Spin
  | .root i x c, t => .root i x (t::c)

inductive Site where
  | a | b | c
  deriving DecidableEq

def sites := [Site.a,.b,.c]
abbrev Setting := Site → Spin
abbrev Energy := Setting → Nat

def low {A : Type u} (cost : A → Nat) :=
  if t : ∃ n, (∃ x, cost x = n) ∧ ∀ y, n ≤ cost y then choose t else 0

def miss (x y : Spin) := if x = y then 0 else 1

def test {A : Type u} (f g : A → Spin) (i j : Site) : Energy :=
  fun s => low fun z => miss (s i) (f z) + miss (s j) (g z)

def sheet {A : Type u} (c : List (A → Spin)) : List Energy :=
  c.flatMap fun f => c.flatMap fun g =>
    sites.flatMap fun i => sites.map (test f g i)

def drift (i : Site) (s : Setting) (x : Spin) : Setting :=
  fun j => if j = i then x else s j

def relax (i : Site) (p : Energy) : Energy := fun s => low fun x => p (drift i s x)
def add (p q : Energy) : Energy := fun s => p s + q s
def cut (p q : Energy) : Energy := fun s => p s - q s

def extend (l : List Energy) : List Energy :=
  l ++ sites.flatMap (fun i => l.map (relax i)) ++
    l.flatMap fun p => l.flatMap fun q => [add p q,cut p q]

def nest (seed : List Energy) : Nat → List Energy
  | 0 => seed
  | d+1 => extend (nest seed d)

end
end Bindery
