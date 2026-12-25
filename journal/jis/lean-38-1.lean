def Inside (n p q i : Nat) :=
  p * den i * q^n < num i * q * q^n + den i ∧
  (num i+1) * q * q^n < p * den i * q^n + den i
def Good (n q : Nat) := 2 ≤ q ∧ ∃ p i, Inside n p q i
def least (n : Nat) := minimum (Good n)
def thirtyEighthEntry := Dyadic.least thirtySeventhEntry
