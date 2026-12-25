structure Basis (m L : Nat) where
  col : Rate
  pos : Rate
  bound : ∀ i, i < L → col i < 2^m
  fits : ∀ i, i < m → pos i < L
  pivot : ∀ i, i < m → col (pos i) = 2^i
  early : ∀ i, i < m → ∀ j, j < pos i → col j < 2^i
def applyBits (c : Rate) : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,x => if x < 2^m then applyBits c m x
    else c m ^^^ applyBits c m (x-2^m)
