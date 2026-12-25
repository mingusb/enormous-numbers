def frontier (g : Grid) (i j : Nat) :=
  g i j ∧ ∀ a b, a ≤ i → b ≤ j → g a b → a = i ∧ b = j
def board (games : List Grid) : Grid :=
  fun i j => ∃ g ∈ games, frontier g i j
def separate (n : Nat) (f : Nat → Nat) :=
  ∀ i j, i < n → j < n → f i = f j → i = j
def placement (B : Grid) (n : Nat) :=
  ∃ r c, separate n r ∧ separate n c ∧ ∀ i, i < n → B (r i) (c i)
def packing (B : Grid) :=
  if h : ∃ n, placement B n ∧ ∀ m, placement B m → m ≤ n then choose h else 0
