inductive Head where
  | tip
  | grow (h : Head)
  | fan (f : Nat → Head)
def spawn (t : Nat) : Head → List Head
  | tip => []
  | grow h => List.replicate (t+1) h
  | fan f => [f t]
