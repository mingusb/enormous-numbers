def Fits (s t : Shape) := ∃ f : space s → space t,
  f (origin s) = origin t ∧ (∀ x y, f (add s x y) = add t (f x) (f y)) ∧
  ∀ x y, f x = f y → x = y
def Small (b : Nat) (s : Shape) := (∀ a ∈ s, 0 < a) ∧ s.sum ≤ b^3
def run (n : Nat) := record Fits (fun i => Small (n+i))
def thirtySeventhEntry := Abelian.run thirtySixthEntry
