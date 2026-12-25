abbrev Row := Nat → Bool
abbrev Space := Row → Prop
abbrev Strip := Row → Bool
abbrev Tile := Strip × Strip
def apart (x y : Row) := ∀ i, x i = true → y i = false
def paint (x y : Row) : List Tile → Bool
  | [] => false
  | a::l => (a.1 x && a.2 y) ^^ paint x y l
def correct (W : Space) (l : List Tile) :=
  ∀ x, W x → ∀ y, W y → paint x y l = decide (apart x y)
def rank (W : Space) :=
  if h : ∃ t, correct W t ∧ ∀ u, correct W u → t.length ≤ u.length
  then (choose h).length else 0
