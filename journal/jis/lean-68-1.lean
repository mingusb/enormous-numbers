def best (k) := peak (close k)
def cost (n) := best (Signals.time n)
def sixtyEighthEntry := Reciprocals.cost sixtySeventhEntry

def cash : Rate
  | 0 => 1
  | j+1 => cash j*(cash j+1)
def den (i) := cash i+1
def share (k i) := cash k/den i
