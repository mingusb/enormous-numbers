def serves (f n m) (x : Rate) :=
  (∀ i, x i < m) ∧
  (∀ i j, x i = x j → x (i+1) = x (j+1)) ∧
  ∀ d, asks f n d → displays x d
def common (f n k) := 0 < k ∧ ∀ d, asks f n d → d ∣ k
def lcm (f n) := minimum (common f n)
