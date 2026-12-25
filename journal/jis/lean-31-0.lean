abbrev Side := Cell × Cell × Bool
abbrev Rim := Cell × Bool
abbrev Tile := (Side × Side) × Rim × Rim
def atSq (X : Rails) (Y : Boards) (i : Int) (j : Nat) : Tile :=
  ((X i j,X (i+1) j),Y i j,Y i (j+1))
