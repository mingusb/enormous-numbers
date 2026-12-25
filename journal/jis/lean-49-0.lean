abbrev History := List Bool
abbrev Account := History → Nat
def fair (m : Nat) (w : Account) :=
  w [] = m ∧ ∀ h, w h ≤ 2*m ∧ w (false::h) + w (true::h) = 2*w h
def noisy (w : Account) : Nat → Account
  | 0 => fun _ => 0
  | k+1 => fun h => if w (false::h) = w h ∧ w (true::h) = w h
      then noisy w k (false::h) + noisy w k (true::h) else 2^(k+1)
