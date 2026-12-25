def reach : Reader → Rate → Nat → Nat
  | endHere,_,i => i
  | ask h,x,i => reach (h (x i)) x (i+1)
def sample (t : Reader) (x : Rate) := chunk (reach t x 0) x
def length (n : Nat) (f : Rate) := reach (many block (n+2)) f 0
def run (n : Nat) := peak (Counter n)
def twentyEighthEntry := Front.run twentySeventhEntry
