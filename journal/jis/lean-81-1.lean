def cost (s : List Packet) :=
  minimum (fun k => ∃ c, valid leftPort rightPort s k c)

def corridor (U : Operator) (f : Rate) (n : Nat) :=
  repeatOp U (f n+1) f n

def run := Levels.corridor switchTime Breakup.run
