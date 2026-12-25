abbrev Policy := Tape → Nat → Bool
def causal (p : Policy) := ∀ x y t, Agree t x y → p x t = p y t
def flips (g : Tape) : Nat → Nat
  | 0 => 0
  | t+1 => flips g t + if g t = g (t+1) then 0 else 1
def bit (s : Nat) := decide (s%2 = 1)
def runs (n : Nat) (b : Box) (x : Tape) (s : Rate) :=
  Eval b.p b.e n 0 0 (s 0) ∧ ∀ t, Scan.read b x t (s t) (s (t+1))
def learns (n : Nat) (b : Box) (p : Policy) :=
  causal p ∧ ∀ x, ∃ s, runs n b x s ∧ ∃ i, ∀ t, i ≤ t → p x t = bit (s t)
