def allowed (P : Nat → Prop) (i j : Nat) :=
  i ≤ j ∧ j ≤ 2*i+1 ∧ (i = j ∨ P i)
def rows (P) (k : Nat) (x : Rate) :=
  (∀ i, i < k → allowed P i (x i)) ∧
  ∀ i j, i < j → j < k → x i ≠ x j
def reliable (P) (d k : Nat) :=
  d ≤ k ∧ ∀ x, rows P k x →
    ∃ y, Agree d x y ∧ ∀ w, rows P w y
