abbrev Form := Tape → Int
def gate (i : Nat) (p : Form) : Form := fun x => if x i then p x else 0
inductive Poly : Nat → Form → Prop
  | const {d} (c : Int) : Poly d (fun _ => c)
  | plus {d p q} : Poly d p → Poly d q → Poly d (fun x => p x + q x)
  | times {d p} (i : Nat) : Poly d p → Poly (d+1) (gate i p)
def sign (b : Bool) (z : Int) := if b then 0 < z else z < 0
