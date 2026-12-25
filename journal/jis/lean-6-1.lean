def pool (budget : Nat) : Nat → List Plant
  | 0 => []
  | h+1 => (List.range (budget+1)).flatMap (fun a =>
      (words (pool budget h) budget).map (root a))
def Allowed (k : Nat) (x : Plant) := x ∈ pool k k
def run (n : Nat) := record Fits (fun i => Allowed (n+i))
def sixthEntry := Garden.run fifthEntry
