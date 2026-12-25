def lasts (T : Score) (d w k) :=
  ∃ z : Nat → Rate, ∀ t, t < k → beat T d w d (z t) (z (t+1))
def limit (n) := minimum fun k =>
  ∀ w, Machine.Output n w → ∀ T, conflict T n w → ¬lasts T n w k
def fiftyFourthEntry := Chorus.limit fiftyThirdEntry

def baton (w : Nat) : Score := fun i s x y =>
  if i < s then x+1 = w ∧ y = 0 else if i = s then y = x+1 else y = x
