def next (x : Nat) : Program → Option Nat
  | [] => none
  | p::ps => if p.2 ∣ x*p.1 then some (x*p.1 / p.2) else next x ps
def Step (P : Program) (x y : Nat) := next x P = some y
def Halt (P : Program) (x k : Nat) :=
  ∃ y, Path (Step P) k x y ∧ next y P = none
def slots (n : Nat) := 4*n+6
def cap (n : Nat) := (slots n)^((slots n)^2)
