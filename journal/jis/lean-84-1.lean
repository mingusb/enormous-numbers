def manifest (f n) (l : List Int) :=
  l.length ≤ n ∧ ∀ x, x ∈ l → Spectrum f n x.natAbs
def service (f n k) := ∀ l, manifest f n l → saved l k
def price (f n) := minimum (service f n)

inductive Plan where
  | bud
  | fan (child : Nat → Plan)
def canopy : Plan := .fan uniform

def run := Levels.control84 price Pasture.run
