inductive Span (G : Poly d → Prop) : Poly d → Prop
  | nil : Span G (fun _ => false)
  | gen {p} : G p → Span G p
  | sum {p q} : Span G p → Span G q → Span G (add p q)
  | mul {p} (a : Vec d) : Span G p → Span G (shift a p)
