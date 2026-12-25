def body : Chain → Tape
  | [] => []
  | (p,e)::s => 9 :: (text p ++ text e ++ body s)
def packet (s : Chain) := body s ++ [10]
inductive Result : Chain → Nat → Nat → Prop
  | done {n} : Result [] n n
  | step {n p e m s r} : Eval p e n 0 0 m → Result s m r →
      Result ((p,e)::s) n r
