import Number107

/-! Small fair walks. Run this file after compiling Number107. The tiny cases
are kernel proofs. The larger checks enumerate their decks with #guard. -/

namespace ReturnLaw.Examples

def finish (x : Ticket) : Bool :=
  x.all fun w => w.getLast?.getD true

theorem empty :
    pool [] = [[]] ∧ pool [0] = [[[]]] ∧ hits (pool [0]) finish = 1 := by
  decide +kernel

theorem twoSteps :
    pool [1] = [[[false]],[[true]],[[true]],[[false]]] ∧
    hits (pool [1]) finish = 2 := by
  decide +kernel

theorem observations :
    report 3 [true,true,false,false,true,false] = [false,true,true] ∧
    report 3 [false,true,false,false,false,true] = [true,false,false] := by
  decide +kernel

/-- For small pools, measure the common divisor directly from all the bins. -/
def compressed (p : List Ticket) : List Ticket :=
  let rows := p.eraseDups.map fun t => (t, hits p (· == t))
  let d := rows.foldl (fun v r => Nat.gcd v r.2) 0
  rows.flatMap fun (t,k) => List.replicate (k/d) t

def checkDeck (p q : List Ticket) : Bool :=
  !q.isEmpty && (p ++ q).eraseDups.all fun t =>
    hits p (· == t) * q.length == hits q (· == t) * p.length

def counts (ns : List Nat) : Nat × Nat × Nat × Nat :=
  let p := pool ns
  let q := compressed p
  (p.length, hits p finish, q.length, hits q finish)

#guard counts [3,2] == (1024,120,128,15)
#guard counts [2,2] == (256,36,64,9)
#guard counts [0,1,0] == (4,2,2,1)
#guard counts [] == (1,1,1,1)
#guard [[],[0],[1],[2],[3],[4],[5],[2,2],[3,2],[0,1,0]].all fun ns =>
  let p := pool ns
  checkDeck p (compressed p)
#guard !(checkDeck (pool [2]) [[[false,false]],[[true,true]]])
#eval [[],[0],[1],[2],[3],[4],[2,2],[3,2]].map fun ns => (ns, counts ns)
#eval (pool [2]).eraseDups.map fun t => (t, hits (pool [2]) (· == t),
  hits (compressed (pool [2])) (· == t))

end ReturnLaw.Examples
#print axioms ReturnLaw.Examples.empty
#print axioms ReturnLaw.Examples.twoSteps
#print axioms ReturnLaw.Examples.observations
