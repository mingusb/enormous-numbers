import CensusPanel

namespace Census
open Classical
noncomputable section

theorem sat {S p} (h : S p) : span S p :=
  fun _ _ _ _ _ _ b => b p h

theorem substantial {p d} (h : algebra d p) : algebra (d+1) p :=
  sat (S:=generatorsAt (d+1) (algebra d)) (Or.inr (Or.inl h))

theorem climb {m n p} (h : algebra m p) (l : m ≤ n) : algebra n p := by
  induction l with
  | refl => exact h
  | step _ ih => exact substantial ih

def subbase : Nat → Column → Prop
  | 0 => fun p => p ∈ atoms ∨ ∃ a ∈ generators, p = valid a
  | n+1 => generatorsAt (n+1) (algebra n)

theorem closed (k : Nat) : algebra k = span (subbase k) := by cases k <;> rfl

theorem free {p} (h : p ∈ atoms) : algebra 0 p :=
  sat (S:=subbase 0) (.inl h)

theorem ground {a n} (w : a ∈ axes n) : algebra n (valid a) := by
  rw [closed]
  apply sat
  cases n with
  | zero => exact .inr ⟨a,w,rfl⟩
  | succ k => exact .inl ⟨a,w,rfl⟩

theorem shift {p f d} (h : algebra d p) (w : f ∈ operations) : algebra (d+1) (f p) :=
  sat (S:=generatorsAt _ _) (.inr (.inr ⟨f,w,p,h,rfl⟩))

def both (p q : Column) : Column := fun M z l => p M z l ∧ q M z l
def opposite (p : Column) : Column := fun M z l => ¬ p M z l

theorem combine {p q d k} (a : algebra d p) (b : algebra k q) :
    algebra (d+k) (both p q) := by
  have g := climb a (Nat.le_add_right d k)
  have h := climb b (Nat.le_add_left k d)
  rw [closed] at g h ⊢
  exact fun _ _ _ _ _ _ e => and_congr (g _ _ _ _ _ _ e) (h _ _ _ _ _ _ e)

theorem negate {p d} (a : algebra d p) : algebra d (opposite p) := by
  rw [closed] at a ⊢
  exact fun _ _ _ _ _ _ e => not_congr (a _ _ _ _ _ _ e)

end
end Census
