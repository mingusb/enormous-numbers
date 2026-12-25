def lamp (O : Rate) (n : Nat) (b : Box) (s : Nat) :=
  ∃ r, Eval b.p b.e n s 0 r ∧ Eval b.q b.d (O r) s n 0
def changes (P : Nat → Prop) (s : Nat) := P s ≠ P (s+1)
def final (P : Nat → Prop) (t : Nat) :=
  ∃ s, t = s+1 ∧ changes P s ∧ ∀ j, s < j → ¬ changes P j
