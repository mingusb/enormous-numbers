def stage (b : Scale) : Nat → Tree
  | 0 => .tip
  | n+1 => excursion b (stage b n)
def atlas (b : Scale) := Tree.fork (stage b)
def core (b : Scale) :=
  explore (atlas b) (excursion b) (atlas b)
def finish (b : Scale) := run b (reflect b (core b))

def invest (b : Scale) : Tree → Scale :=
  Tree.rec (motive := fun _ => Scale) b
    (fun _ f => visit (fun i => finish (f i)))
def reserve := invest fuel (core fuel)
def value := finish reserve (reserve 0)

noncomputable def hundredFourthEntry := Canopy.value
