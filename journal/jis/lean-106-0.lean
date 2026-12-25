def fresh (p : Job) : Lane := (p,start p)
def tick (l : Lane) : Lane := (l.1,step l.1.code l.2)
def round : Nat → List Lane
  | 0 => []
  | r+1 => (round r ++ (batch r).map fresh).map tick
def flags (r : Nat) : List Bool := (round r).map fun l => l.2.isNone
def trace : Nat → List Bool
  | 0 => []
  | r+1 => flags (r+1) ++ trace r
