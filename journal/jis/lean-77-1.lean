def lengths : Nat → Nat × Nat
  | 0 => (0,0)
  | d+1 =>
    let (u,v) := lengths d
    (2*v+1,2*v+u+2)
def cost : List Peg → Peg → Nat
  | [],_ => 0
  | a::l,g =>
    if g=a then cost l g else
      let (u,v) := lengths l.length
      cost l (back a) + 1 + v + (if g=next a then 0 else u+1)
