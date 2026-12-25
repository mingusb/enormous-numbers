inductive Can : Nat → Nat → Nat → Prop where
  | done {e t} : Can e t 0
  | test {e t a b} : Can e t a → Can (e+1) t b → Can (e+1) (t+1) (a+b+1)
def reach : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | e+1, t+1 => reach e t + reach (e+1) t + 1
def coversAll (f n t) := ∀ m, Spectrum f n m → Can (n+1) t m
def price (f n) := minimum (coversAll f n)
