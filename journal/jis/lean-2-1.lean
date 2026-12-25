def stage (r : Nat) : Operator := repeatOp jump r promote
def diagonal (f : Rate) (n : Nat) := stage (f n) f n
def secondEntry := diagonal mask (2^512)
