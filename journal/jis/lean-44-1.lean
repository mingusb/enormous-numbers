def pad (x : Bits) : Query.Tape := fun i => x.getD i false
def Enough (n k) := ∀ f, Suite.Allowed n f →
  ∀ x y, same k x y → f (pad x) = f (pad y)
def depth (n) := minimum (Enough n)
def fortyFourthEntry := Intervals.depth fortyThirdEntry
