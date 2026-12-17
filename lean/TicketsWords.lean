import Init

/-! A reader accepts a word if all its tickets are valid and none
is seen twice. Two prefixes occupy the same state precisely when
every possible continuation has the same acceptance result. -/
namespace Tickets
open Classical
noncomputable section

abbrev Word := List Nat
abbrev Language := Word → Prop

def readable (n : Nat) (w : Word) := w.Nodup ∧ ∀ i ∈ w, i < n

def same (L : Language) (u v : Word) :=
  ∀ tail : Word, L (u ++ tail) ↔ L (v ++ tail)

def representatives (L : Language) (r : List Word) :=
  (∀ u, ∃ v ∈ r, same L u v) ∧ r.Pairwise (fun u v => ¬ same L u v)

def memory (n : Nat) :=
  if h : ∃ r, representatives (readable n) r then (choose h).length else 0

abbrev Beacon := Nat → Prop

def delay (f : Beacon) :=
  if h : ∃ t, f t ∧ ∀ j, f j → t ≤ j then choose h else 0

def supply (l : List Beacon) := (l.map delay).foldl max 0

end
end Tickets
