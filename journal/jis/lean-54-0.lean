abbrev Score := Nat → Nat → Nat → Nat → Prop
def fits (d w : Nat) (x : Rate) := ∀ i, i < d → x i < w
def beat (T : Score) (d w cut : Nat) (x y : Rate) :=
  fits d w x ∧ fits d w y ∧
  ∃ s, s < d ∧ ∀ i, i < d → i ≠ cut → T i s (x i) (y i)
def infinite (T : Score) (d w cut) :=
  ∃ z : Nat → Rate, ∀ t, beat T d w cut (z t) (z (t+1))
def conflict (T : Score) (d w) :=
  ¬infinite T d w d ∧ ∀ i, i < d → infinite T d w i
