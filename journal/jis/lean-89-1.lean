def cap (c : Nat → Rate) := newRow (weave c)
def alongTree (g : Rate) : Plan → Rate
  | .bud => newRow g
  | .fan c => cap (fun i => alongTree g (c i))
def listAll (g : Rate) : Nat → Rate
  | 0 => g
  | k+1 => alongTree g (plan g (decode k))
def full (g : Rate) := cap (listAll g)

def run := Levels.control89 price OwnCode.run
