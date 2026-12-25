def covers (m k : Nat) :=
  ∃ L, Walk m 0 L ∧ L.length = k ∧ ∀ t, t < 2*m → t ∈ L
def length (m) := minimum (covers m)
def windows (n) := length (2^Quotes.cost n)
def seventyFirstEntry := Loops.windows seventiethEntry
