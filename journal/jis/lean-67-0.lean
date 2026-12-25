abbrev Word := List Nat
abbrev Mask := Nat → Prop
def same (k : Nat) (I : Mask) (w v : Word) :=
  ∀ j, j < k → I j → w[j]? = v[j]?
def part (k) (l w : Word) := w.Sublist l ∧ w.length = k
def canonical {A : Type} (k) (I) (C : Word → A) (l) :=
  ∀ w v, part k l w → part k l v → (C w = C v ↔ same k I w v)
def long (n k : Nat) (l : Word) := ∃ a ∈ l, n+a+k+1 ≤ l.length
