import Init

/-! A conflict graph lists the pairs that cannot share a committee.
Include the diagonal so a candidate in the committee is already covered.
A committee is full when every outsider conflicts with a member. -/
namespace Caucus
open Classical
noncomputable section

abbrev Roster := List Nat
abbrev Conflict := Nat → Nat → Prop
abbrev Committee := Nat → Prop

def graph (r : Conflict) := (∀ x, r x x) ∧ ∀ x y, r x y → r y x

def full (r : Conflict) (v : Roster) (s : Committee) :=
  (∀ x ∈ v, ∀ y ∈ v, s x → s y → r x y → x = y) ∧
  ∀ x ∈ v, ∃ y ∈ v, r x y ∧ s y

def distinct (v : Roster) (s t : Committee) := ¬ ∀ i ∈ v, s i ↔ t i

def family (r : Conflict) (v : Roster) (l : List Committee) :=
  (∀ s ∈ l, full r v s) ∧ l.Pairwise (distinct v)

def possible (n k : Nat) :=
  ∃ v : Roster, ∃ r l, v.length = n ∧ v.Nodup ∧ graph r ∧ family r v l ∧ l.length = k

def maximum (n : Nat) :=
  if h : ∃ k, possible n k ∧ ∀ j, possible n j → j ≤ k then choose h else 0

end
end Caucus
