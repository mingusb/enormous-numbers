def masked (x y : Tape) : Tape := fun i => x i && y i
def Correct (f : Tape → Bool) (K : Nat) (E : Writer) (D : Reader) :=
  ∀ x y, 7*K ≤ 8*tally (List.range K) (fun s => D s (E s x) y = f (masked x y))
def Works (f : Tape → Bool) (b : Nat) :=
  ∃ K, 0 < K ∧ ∃ E D, (∀ s x, E s x < 2^b) ∧ Correct f K E D
