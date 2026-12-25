def Possible (n : Nat) (T : List Tile) (s : Tape) (w : Nat) :=
  ∃ h l X Y, Fits n T s w h l X Y
def First (n : Nat) (T : List Tile) (s : Tape) (w : Nat) :=
  T ∈ words (stock n) (stock n).length ∧ Cells.Limited (sites n) (alphabet n) s ∧
  Possible n T s w ∧ ∀ v, Possible n T s v → w ≤ v
def width (n : Nat) := peak (fun w => ∃ T s, First n T s w)
def thirtyFirstEntry := Mosaic.width thirtiethEntry
