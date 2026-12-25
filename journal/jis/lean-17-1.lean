  | switch {k a b r} : React n (hot k a b r) (cold a b (put k r))
  | returnOne {a b r} : React n (cold a (b+1) r) (cold (a+1) b r)
  | reset {a b r} : React n (cold a b r) (idle a b r)
def total (n : Nat) := Census.count (React n) (start n)

def seventeenthEntry := Reactor.total sixteenthEntry
