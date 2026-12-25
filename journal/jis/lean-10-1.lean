def lift : Head → Head → Head
  | tip => grow
  | grow h => fun a => fan (fun t => repeatOp (lift h) (t+1) a)
  | fan f => fun a => fan (fun t => lift (f t) a)
def crown (k : Nat) := repeatOp (fun h => lift h tip) k tip
def summit := fan crown
def run (n : Nat) :=
  peak (fun m => Battle (List.replicate n summit) n m) - n
def tenthEntry := Hydra.run ninthEntry
