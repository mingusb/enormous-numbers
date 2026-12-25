def splitAt (h : Rate) (p : Cmd) (s : List Nat) :=
  ∃ k t, Run h p (s.length::(s++[0])) ((k+1)::t)
inductive Writes (h : Rate) (p : Cmd) : List Nat → Plan → Prop where
  | bud {s} : ¬ splitAt h p s → Writes h p s .bud
  | fan {s a} : splitAt h p s →
      (∀ i, Writes h p (s++[i]) (a i)) → Writes h p s (.fan a)

def engine85 := assemble short (planned Freight.run engine84)

def run := Levels.control85 price Freight.run
