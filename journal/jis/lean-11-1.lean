  | product {a c s r} : Rule (mult a 0 c s r) (run a c s r)
  | group {a b c s r} : Rule (mult a (b+1) c s r) (plus a b c a s r)
  | sum {a b c s r} : Rule (plus a b c 0 s r) (mult a b c s r)
  | unit {a b c d s r} : Rule (plus a b c (d+1) s r) (plus a b (c+1) d s r)
  | erase {b} : Rule (drain (b+1)) (drain b)
def proofLength (n : Nat) := distance Rule (start n n) (drain 0)
def eleventhEntry := Rewrite.proofLength tenthEntry
