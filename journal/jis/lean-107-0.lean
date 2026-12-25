abbrev Tape := List Bool
abbrev Ticket := List Tape
def words : Nat → List Tape
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def heads : Tape → Nat
  | [] => 0
  | b :: bs => b.toNat + heads bs
def home (w : Tape) (i : Nat) : Bool :=
  decide (heads (w.take (2 * i)) = i)
def report (n : Nat) (w : Tape) : Tape :=
  (List.range n).map fun i => home w (i+1)
def pool : List Nat → List Ticket
  | [] => [[]]
  | n :: ns =>
    (words (2*n)).flatMap fun w => (pool ns).map (report n w :: ·)
