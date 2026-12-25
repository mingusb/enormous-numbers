def fair (d : Nat) (l : Bag) := l.length = d ∧ d ∣ l.sum
def picks (d : Nat) (l : Bag) :=
  ∃ a r, l.Perm (a ++ r) ∧ fair d a
def guarantees (d k : Nat) := ∀ l : Bag, k ≤ l.length → picks d l
def price (f n) := minimum (enough f n)
