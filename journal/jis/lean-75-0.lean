def visit : Nat → (Nat → Prop) → Rate → Prop
  | 0,P,_ => P 0
  | k+1,P,x => ∀ b, ∃ j, b ≤ j ∧ visit k (fun t => P (x (j+2)+t)) x
def test (O : Rate) (n : Nat) (b : Box) (x : Rate) :=
  visit n (fun t => ∃ r, Eval b.p b.e n (x 0) 0 r ∧
    Eval b.q b.d (O r) (x 1) t 0) x
