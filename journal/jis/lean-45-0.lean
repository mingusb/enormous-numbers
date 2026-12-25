abbrev Test := Tape → Prop
abbrev Box := Test × Test
abbrev Family := List Box
def hits : Nat → Tape → Tape → Nat
  | 0,_,_ => 0
  | k+1,x,y => (x 0 && y 0).toNat + hits k (fun i => x (i+1)) (fun i => y (i+1))
def accepts (B : Box) (x y : Tape) := B.1 x ∧ B.2 y
