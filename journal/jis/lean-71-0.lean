inductive Walk (m : Nat) : Nat → List Nat → Prop
  | start : Walk m 0 []
  | take {v L t} : Walk m v L → t < 2*m →
      t%m = v → Walk m (t/2) (t::L)
