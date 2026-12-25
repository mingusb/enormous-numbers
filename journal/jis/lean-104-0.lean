inductive Tree where
  | tip
  | fork (branch : Nat → Tree)
abbrev Scale := Nat → Nat
def batch (g : Nat → Scale) (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => g k (batch g n k)
def visit (g : Nat → Scale) (n : Nat) :=
  2 ^ (batch g n (g 0 n) + 1)
def run (b : Scale) : Tree → Scale :=
  Tree.rec (motive := fun _ => Scale) b (fun _ r => visit r)

def reflect (b : Scale) (t : Tree) : Tree :=
  .fork (ahead t (forest (run b t)))
