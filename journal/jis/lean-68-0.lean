def total (f : Rate) : Rate
  | 0 => 0
  | k+1 => total f k + f k
def fits (k Q : Nat) (x X : Rate) :=
  0 < Q ∧ (∀ i, i < k → x i*X i = Q) ∧
  (∀ i j, i ≤ j → j < k → x i ≤ x j) ∧ total X k < Q
def close (k m : Nat) :=
  ∃ Q x X, fits k Q x X ∧ m*(Q-total X k) ≤ Q
