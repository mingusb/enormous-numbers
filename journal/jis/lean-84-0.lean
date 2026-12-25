def demands : List Int → List Int
  | [] => []
  | [_] => [0]
  | x::y::l => (x-y) :: demands (y::l)
def cost : List Int → Nat
  | [] => 0
  | x::l => x.natAbs + cost l
def center (t : Int) (l : List Int) := l.map (fun x => x-t)
def budget (l : List Int) := minimum (saved l)
