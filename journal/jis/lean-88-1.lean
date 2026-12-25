def newRow (f : Rate) (i : Nat) :=
  if i%2=0 then f (i/2) else bit f (i/2)
def stages (g : Rate) (k : Nat) := repeatOp newRow k g
def all (g : Rate) := weave (stages g)

def source88 : Source := fun U f => OwnCode.all (source87 U f)
def run := Levels.control88 settle Drops.run
