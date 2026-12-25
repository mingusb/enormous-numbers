def Fits (p : Port) (s t : Word) := ∃ z, s = p.1 ++ z ∧ t = p.2 ++ z
def Move (D : List Tile) (s t : Board) :=
  ∃ q ∈ D, Fits q.1 s.1 t.1 ∧ Fits q.2 s.2 t.2
def Clears (G : Game) (k : Nat) := Path (Move G.2) k G.1 ([],[])
