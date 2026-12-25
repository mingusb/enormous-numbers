def total (f : Account) : Nat → Account
  | 0 => f
  | k+1 => fun h => total f k (false::h) + total f k (true::h)
def good (w : Account) (t l : Nat) :=
  2 * total (noisy w l) t [] < 2^(t+l)
def enough (g : Rate) (n b : Nat) :=
  ∀ w, fair (n+1) w → ∃ t, n ≤ t ∧ t ≤ b ∧ good w t (g t - t)
def delay : Nat → Rate
  | 0 => fun n => n+1
  | d+1 => fun n => minimum (enough (delay d) n)
def fortyNinthEntry := Capital.delay fortyEighthEntry fortyEighthEntry
