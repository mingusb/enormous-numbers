def Chain (k t : Nat) (x : Nat → Word) := ∀ i, block k (fence t x i) (x i)

def span (n : Nat) (x : Nat → Word) := Front.length n (edge ∘ x)
def Found (n N : Nat) (C : Paint) :=
  ∃ x, Chain n n x ∧ edge (x (span n x)) < N ∧
    ∃ c : Rate, ∀ a ∈ hand n x (span n x+1), C a.2 = c a.1
def run (n) := peak (FiniteDye.Bad n (Found n))
def fortyFirstEntry := Stacks.run fortiethEntry
