def size (n) := minimum (fun k => ∃ L, reliable n L ∧ L.length = k)
def fiftyFirstEntry := Sensors.size fiftiethEntry
def simplex : Nat → Panel
  | 0 => [fun _ => false]
  | k+1 =>
    (simplex k).map (fun f x => f (x/2)) ++
    (simplex k).map (fun f x => (x.testBit 0) ^^ f (x/2))
