abbrev Arena := Nat → Nat → Nat → Nat → Prop
inductive Win (T : Arena) : Nat → Prop
  | move {s} (a : Nat) (total : ∀ b, ∃ r, T s a b r)
      (next : ∀ b u, T s a b (u+1) → Win T u) : Win T s
def opening (T : Arena) (s a : Nat) :=
  (∀ b, ∃ r, T s a b r) ∧ ∀ b u, T s a b (u+1) → Win T u
def rules (g : Box) : Arena := Eval g.q g.d
def score (n : Nat) (g : Box) (k : Nat) :=
  Size n g ∧ ∃ m, Eval g.p g.e n 0 0 m ∧
    opening (rules g) (2*m) k ∧ ∀ j, opening (rules g) (2*m) j → k ≤ j
def stake (n) := peak (fun k => ∃ g, score n g k)
def fiftyEighthEntry := Bid.stake fiftySeventhEntry
