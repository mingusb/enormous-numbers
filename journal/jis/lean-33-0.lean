structure Partition where
  name : Rate
  cut : Rate
  hit : ∀ i, name (cut i) = i
  before : ∀ i j, i < cut j → name i < j
def comp (q p : Partition) : Partition where
  name := q.name ∘ p.name
  cut := p.cut ∘ q.cut
  hit := fun i => by simp [p.hit,q.hit]
  before := fun i j h => q.before _ _ (p.before _ _ h)
def pre (p : Partition) (k : Nat) : Word := chunk (p.cut k) p.name
