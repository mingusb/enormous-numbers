abbrev Fits := Embeds (fun a b : Nat => a ≤ b)
def Small (k : Nat) (w : List Nat) := w.length ≤ k ∧ ∀ a ∈ w, a ≤ k
def run (n : Nat) := record Fits (fun i => Small (n+i))
def fifthEntry := Words.run fourthEntry
