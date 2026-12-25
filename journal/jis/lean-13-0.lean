inductive Packet (f : Rate) (N : Nat) : Nat → List Nat → Prop
  | done {i} : Packet f N i []
  | fresh {i j w} : i ≤ j → j < N → Packet f N (j+1) w → Packet f N i (f j :: w)
  | merge {i j y w} : i ≤ j → j < N → Packet f N (j+1) (y::w) →
      Packet f N i (plus (f j) y :: w)
