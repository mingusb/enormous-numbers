def safe (k : Nat) (B : Box) := ∀ x y, accepts B x y → hits k x y ≠ 1
def cover (k : Nat) (l : Family) :=
  (∀ B ∈ l, safe k B) ∧ ∀ x y, hits k x y = 0 → ∃ B ∈ l, accepts B x y
def cost (k) := minimum (fun r => ∃ l, cover k l ∧ l.length = r)
def fortyFifthEntry := Receipts.cost (Reactor.total fortyFourthEntry)
