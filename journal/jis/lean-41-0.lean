def fall (w : Word) := w.flatMap fun a =>
  if (unpack a).2 ≤ 1 then [] else [pair (unpack a).1 ((unpack a).2 - 1)]

def slide (k j : Nat) (w : Word) :=
  if j = 0 then [] else repeatOp fall (k-j) w
def deal (k : Nat) (w : Word) (D : List Card) :=
  D.flatMap fun a => (List.range (k+1)).map fun j =>
    (max a.1 j, a.2 ++ slide k j w)
def hand (k : Nat) (x : Nat → Word) : Nat → List Card
  | 0 => [(0,[])]
  | m+1 => deal k (x m) (hand k x m)
