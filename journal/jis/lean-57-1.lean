def part (l : Side) (b : Bool) := (l.filter (fun a => a.2 == b)).map Prod.fst
def side (l : Side) : Bool :=
  if (part l true).length > (part l false).length then true
  else if (part l false).length > (part l true).length then false
  else (l.headD (0,false)).2
def label (k : Nat) (C : Paint) (l : Side) : Atom :=
  let b := side l
  let s := part l b
  if k ≤ s.length then (2*(k-1)+C s,b) else (l.length-1,b)

def paint (u : Nat) : Paint := fun l => minimum (fun x => x ∈ l ∨ x = u)
