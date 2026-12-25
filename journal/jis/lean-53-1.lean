def read (d : Nat) : Nat → Nat → Nat → Prop
  | 0,t,u => u = t+1
  | r+1,t,u => ∃ (l : List (Vec d)) (a : Vec d),
      free t l ∧ ¬free t (a::l) ∧
      Rewrite.Path (fun i j => read d r (i+1) j) (l.length+1) t u
def last (n) := peak (read n n n)
def fiftyThirdEntry := Reset.last fiftySecondEntry
