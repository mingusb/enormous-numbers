def enough (f : Rate) (n k : Nat) :=
  ∀ p q, testable f n p → testable f n q →
    (∀ i, i < k → (answers f n p i ↔ answers f n q i)) →
    ∀ i, answers f n p i ↔ answers f n q i
def length (f n) := minimum (enough f n)
def run := length CircuitTowers.moves
def seventyEighthEntry := Trials.run seventySeventhEntry
