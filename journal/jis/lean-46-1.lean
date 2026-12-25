inductive Play (m : Nat) (R : Move) : Log → Nat → Nat → Prop
  | stop {u a} : quiet m u → Play m R u a a
  | spill {u i a b c} : hot m u i → R i a b →
      Play m R (add u i) b c → Play m R u a c
def runs : Nat → Nat → Nat → Prop
  | 0,m,b => b = m+1
  | d+1,m,b => Play m (fun i => runs (d - i.natAbs)) zero m b
termination_by d _ _ => d
decreasing_by omega
def floor (m : Nat) := minimum (runs m m)
def fortySixthEntry := Sand.floor fortyFifthEntry
