def present (n N : Nat) (C : Dye) :=
  ∃ (s : Nat → Pair) (c : Nat),
    let l := n+(s 0).1+2
    (∀ i, i < l → 2 ≤ (s i).2 ∧ ∀ x ∈ points (n+i) (s i), x < N) ∧
    ∀ i j, i < j → j < l → ∀ x ∈ points (n+i) (s i), ∀ y ∈ points (n+j) (s j),
      x < y ∧ C x y = c
