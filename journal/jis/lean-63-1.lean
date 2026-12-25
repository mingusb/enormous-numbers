def order (f : Map) (k : Nat) :=
  0 < k ∧ fixes f k ∧ ∀ t, 0 < t → fixes f t → k ≤ t
def candidate (n k) := ∃ b, Size n b ∧ order (move n b) k
def largest (n) := peak (candidate n)
def sixtyThirdEntry := PrefixOrder.largest sixtySecondEntry

def rotor (k : Nat) : Map := fun x i =>
  if i < k ∧ ones x i = 0 then !x i else x i
def width (m) := Stair.layer 1 (Stair.layer 1 m)
def check := test z (Beacons.probe (call x zero x)) (inc zero)
