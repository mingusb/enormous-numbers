abbrev Links (X : Type) := Nat → Nat → X → X → Prop
abbrev Paint (X : Type) := Nat → Nat → X → X → Nat
abbrev Shape := Nat → Nat → Prop
def Valid {X} (n : Nat) (C : Paint X) := ∀ i j x y, C i j x y < n
def supports (n t : Nat) :=
  ∃ (k : Nat) (X : Type) (L : List X) (G : Links X),
    L ≠ [] ∧ k * L.length = t ∧ Shows n k L G
def size (n) := minimum (supports n)
def fortyEighthEntry := Partite.size fortySeventhEntry
