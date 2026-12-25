def fenced (m k : Nat) :=
  ∃ (S : Grid) (b : Nat) (l r u v : List Cell),
    (∀ x y, S x y → x ≤ b ∧ y ≤ b) ∧ room S m ∧
    edges S l r ∧ edges (fun x y => S y x) u v ∧
    l.length + r.length + u.length + v.length ≤ k
def cap (k : Nat) := (k/4)*((k/2+1)/2)
def price (f n) := minimum (enough f n)

def run := Levels.control83 price Coins.run
