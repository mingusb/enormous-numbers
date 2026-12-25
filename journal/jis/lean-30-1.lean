def Budget (n : Nat) (R : Rule) (w : Tape) :=
  R (blank,blank,blank) = blank ∧
  Limited (Vanish.triples (alphabet n)) (alphabet n) R ∧
  Limited (sites n) (alphabet n) w
def Life (n k : Nat) :=
  ∃ R w, Budget n R w ∧ Path (Move R) k w dead
def run (n : Nat) := peak (Life n)
def thirtiethEntry := Cells.run twentyNinthEntry
