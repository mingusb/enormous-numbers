def possible (d k : Nat) :=
  ∃ f, equal d f ∧ 0 < k ∧ faces f (d+2) = 2*k
def least (d) := minimum (possible d)
def cost (n) := least (Suite.horizon n)
def sixtyFirstEntry := Dice.cost sixtiethEntry

def shift (f : Weights) : Weights
  | 0 => 0
  | i+1 => f i
def grow (j : Nat) (f : Weights) : Weights :=
  fun i => shift f i - point j*f i
def poly : Nat → Weights
  | 0 => fun i => if i=0 then 1 else 0
  | j+1 => grow j (poly j)
