abbrev Sheet := (d : Nat) × Poly d
def Injects (f : Fin d → Fin e) := ∀ i j, f i = f j → i = j
def send (f : Fin d → Fin e) (x : Vec d) : Vec e := fun j =>
  if h : ∃ i, f i = j then x (choose h) else 0
def rename (f : Fin d → Fin e) (p : Poly d) : Poly e :=
  fun y => decide (∃ x, p x = true ∧ send f x = y)
def Old (s : Nat → Sheet) (i) (p : Sheet) := ∃ j < i, s j = p
def Bounds (t : Nat) (p : Sheet) := p.1 ≤ t^3 ∧ Small t p.2
