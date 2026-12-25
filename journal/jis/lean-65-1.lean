def outputs (O n t) := ∃ b, Size n b ∧ final (lamp O n b) t
def latest (O n) := peak (outputs O n)
def tier : Nat → Rate
  | 0 => id
  | j+1 => latest (tier j)
def time (n : Nat) := tier (n+1) n
def sixtyFifthEntry := Signals.time sixtyFourthEntry

def depth (n) := repeatOp Machine.best (n+1) n
