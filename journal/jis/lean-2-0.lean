def repeatOp {α : Type} (T : α → α) : Nat → α → α
  | 0,x => x
  | n+1,x => T (repeatOp T n x)
def promote (f : Rate) (n : Nat) := repeatOp f (n+2) n
def jump (T : Operator) (f : Rate) (n : Nat) :=
  let g := repeatOp T (f n) f
  g (g n)
