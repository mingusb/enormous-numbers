import CensusRate

namespace Kinetic
noncomputable section
open TreeColors

set_option exponentiation.threshold 600 in
theorem baseline {k} (w : 4 ≤ k) : 10^110 ≤ pulse k := by
  have a := Nat.le_trans (by decide : 10^110 ≤ 2^450)
    (Nat.pow_le_pow_right (n:=2) (by decide) (by decide : 450 ≤ 2^64))
  exact Nat.le_trans a (Nat.le_trans (Nat.le_of_lt energy) (charged w))

theorem triples {k} (w : 4 ≤ k) : 3 * pulse k < pulse (k+1) := by
  have b := baseline w
  have h : 4 ≤ pulse k := Nat.le_trans (by decide) b
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (by decide) h))
    (squareBound _ h)) (gain k)

theorem window {k d x} (hk : 4 ≤ k) (hd : d ≤ pulse k) (hx : x ≤ pulse k) :
    heat (10^110 + d + x) ≤ pulse (k+2) := by
  apply later (m:=pulse (k+1))
  have b := baseline hk
  have t := triples hk
  omega

end
end Kinetic
