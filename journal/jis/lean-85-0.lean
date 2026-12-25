inductive Expr where
  | tip
  | pair (a b : Expr)
inductive Fits : Expr → Nat → Prop where
  | leaf {k} : 0 < k → Fits tip k
  | first {a b k} : Fits a k → Fits b (k-1) → Fits (pair a b) k
  | second {a b k} : Fits b k → Fits a (k-1) → Fits (pair a b) k
def need : Expr → Nat
  | tip => 1
  | pair a b =>
    if need a = need b then need a+1 else max (need a) (need b)
