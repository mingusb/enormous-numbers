inductive React (n : Nat) : Mark → Mark → Prop
  | release {a b r} : React n (idle a b (put 0 r)) (idle (a+1) b r)
  | activate {k a b r} : k < n → React n (idle a b (put (k+1) r)) (hot k a b r)
  | transfer {k a b r} : React n (hot k (a+1) b r) (hot k a (b+1) (put k r))
