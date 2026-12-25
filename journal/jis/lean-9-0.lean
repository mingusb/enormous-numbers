inductive Walk (b : Box) (x : Tape) : Nat → Nat → Bool → Prop
  | off {i s} : read b x i s 0 → Walk b x i s false
  | on {i s} : read b x i s 1 → Walk b x i s true
  | move {i s r v} : read b x i s (r+2) → Walk b x (i+1) r v → Walk b x i s v
