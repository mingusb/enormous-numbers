def answer (f p n) :=
  if e : ∃ y, Solves f p n y then choose e + 1 else 0
def table (f : Rate) := hub f (answer f)
def archive (g : Rate) : Plan → Rate
  | .bud => table g
  | .fan c => table (hub g (fun p => archive g (c (depth p-1))))

def source87 : Source := fun U f => hub (directory U f)
  (catalogue (agenda engine85 control85) U f)
def run := Levels.control87 price Infill.run
