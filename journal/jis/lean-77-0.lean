inductive Move : List Peg → List Peg → Prop
  | small {x y} (a : Peg) : Move x y → Move (a::x) (a::y)
  | turn (a : Peg) (d : Nat) :
      Move (a::stack (back a) d) (next a::stack (back a) d)
def distance (x : List Peg) (g : Peg) :=
  minimum (fun k => Path Move k x (stack g x.length))
def moves (n) := distance (stack red (Echo.result n)) gold
