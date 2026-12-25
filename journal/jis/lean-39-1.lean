def coeff (p : List Term) (c : Term → Int) (k : Nat) :=
  (p.map fun m => c m * (part m k : Int)).sum
def Fits (n : Nat) (p : List Term) (c : Term → Int) :=
  p.Nodup ∧ p.length ≤ n+1 ∧ (∃ m ∈ p, m.1 = 0) ∧
  ∀ m ∈ p, m.2 ≤ n ∧ c m ≠ 0
def Silent (n t : Nat) :=
  ∃ p c, Fits n p c ∧ ∀ k < t, coeff p c k = 0
def order (n) := peak (Silent n)
def thirtyNinthEntry := Series.order thirtyEighthEntry
