inductive Rule : State → State → Prop
  | finish {x} : Rule (start x 0) (drain x)
  | launch {k r} : Rule (start (k+2) (r+1)) (run (k+2) (k+2) [k] r)
  | result {a b r} : Rule (run a b [] r) (start b r)
  | base {a b s r} : Rule (run a b (0::s) r) (mult a b 0 s r)
  | one {a k s r} : Rule (run a 0 ((k+1)::s) r) (run a 1 s r)
  | expand {a b k s r} :
      Rule (run a (b+1) ((k+1)::s) r) (run a b ((k+1)::k::s) r)
