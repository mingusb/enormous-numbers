def hub (f : Rate) (R : Cmd → Rate) (i : Nat) :=
  if i%2=0 then f (i/2)
  else if a : ∃ u : Cmd × Nat, address u.1 u.2 = i then
    R (choose a).1 (choose a).2
  else 0

def seasons (H : Library) (U : Operator) (f : Rate) (n : Nat) :=
  U (calls H U f) n + 1
def react (H : Library) (T : Rule) : Rule :=
  fun U f n => repeatOp (T U) (seasons H U f n) f n

def run := Levels.control86 price Slots.run
