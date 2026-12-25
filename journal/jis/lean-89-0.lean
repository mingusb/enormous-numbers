def ones : Word → Nat
  | [] => 0
  | b::s => b.toNat + ones s
def sum : Word → Nat
  | [] => 0
  | b::s => sum s + ones (b::s)
inductive Put (b : Bool) : Word → Word → Prop where
  | front {s} : Put b s (b::s)
  | later {x s t} : Put b s t → Put b (x::s) (x::t)
def correct (m k : Nat) :=
  0 < k ∧ ∀ (s : Word) b c t u, s.length+1=m →
    Put b s t → Put c s u → sum t % k = sum u % k → t=u
