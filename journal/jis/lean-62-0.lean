abbrev Word := List Nat
abbrev Point := Word × Nat
abbrev Site := Point × Bool
def inflate : Word → Word
  | [] => []
  | 0::l => 0::inflate l
  | (j+1)::l => (j+1)::j::inflate l
def up (f : Word → Word) : Point → Point
  | (w,0) => (f w,0)
  | (w,k+1) => if ∃ v, f v = w then (w,k+1) else (w,k)
def down (f : Word → Word) (p : Point) : Point :=
  if h : ∃ v, f v = p.1 then
    if p.2 = 0 then (choose h,0) else p
  else (p.1,p.2+1)
