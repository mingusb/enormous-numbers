def load (f n p q) := minimum (Solves f (Cmd.seq p q) n)
def traffic (f : Rate) (n : Nat) : List Packet :=
  once ((pool n).flatMap fun p =>
    (pool n).flatMap fun q =>
      (List.range (load f n p q)).map (fun j => (p,q,j)))
def switchTime (f n) := cost (traffic f n)
