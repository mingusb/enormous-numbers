import Init

/-! Color an infinite ruler. Distances in rare classes are forbidden
between identically colored marks. A class is rare exactly when
its appearances are bounded. -/
namespace Distances
open Classical
noncomputable section

abbrev Pattern := Nat → Nat → Prop

def rare (p : Pattern) (d : Nat) := ∃ k, ∀ e, p d e → e < k

def proper (p : Pattern) (k : Nat) (c : Nat → Nat) :=
  (∀ i, c i < k) ∧ ∀ i d, 0 < d → rare p d → c i ≠ c (i+d)

def chromatic (p : Pattern) :=
  if h : ∃ k, (∃ c, proper p k c) ∧ ∀ j c, proper p j c → k ≤ j then choose h else 0

end
end Distances
