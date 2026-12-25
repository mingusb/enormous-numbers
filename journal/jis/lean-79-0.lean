def asks (f n d) := 0 < d ∧ Spectrum f n d
def displays (x : Rate) (d : Nat) :=
  ∃ b, ∃ decode : Rate, ∀ i, b ≤ i → decode (x i) = i % d
def price (f n) := minimum (fun m => ∃ x, serves f n m x)
def run := price Trials.run
