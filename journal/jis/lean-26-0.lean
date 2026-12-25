inductive Perm
  | point
  | fork (down : Bool) (u v : Perm)
  deriving Inhabited
def inv : Perm → Nat → Nat → Bool
  | point, _, _ => false
  | fork s u v, i, j =>
    if j < width u then inv u i j
    else if i < width u then s
    else inv v (i-width u) (j-width u)
