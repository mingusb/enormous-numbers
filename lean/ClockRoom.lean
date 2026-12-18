import ClockIncrease

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

open TreeColors
attribute [local irreducible] first hundredSixthEntry hundredSeventhEntry

theorem layersMono {a b : Nat} (h : a ≤ b) : layers a ≤ layers b :=
  Nat.mul_le_mul (Nat.add_le_add_right h _) (Nat.pow_le_pow_right (by decide) h)

theorem layersLarge (b : Nat) : b < layers b :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ (by omega))

theorem triple {b : Nat} (h : 256 ≤ b) :
    layers b + 200030 ≤ 2^(2^b) := by
  have space : 2*b + 1 ≤ 2^b := by
    have e : b-1 ≤ 2^(b-2) := by have := Nat.lt_two_pow_self (n:=b-2); omega
    have q := Nat.mul_le_mul_right 4 e
    rw [show 4 = (2:Nat)^2 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega)] at q
    omega
  have hi : 200030 ≤ 2^b :=
    Nat.le_trans (by decide : 200030 ≤ 2^18) (Nat.pow_le_pow_right (by decide) (by omega))
  have lo : 200030 ≤ 2^b * 2^b := Nat.le_trans hi (Nat.le_mul_of_pos_right _ (by omega))
  calc
    layers b + 200030 ≤ 2^b * 2^b + 2^b * 2^b :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) lo
    _ = 2^(2*b + 1) := by rw [← Nat.pow_add, Nat.pow_succ, Nat.two_mul, Nat.mul_two]
    _ ≤ 2^(2^b) := Nat.pow_le_pow_right (by decide) space

def rangeEnd (a : Nat) := 2^a

theorem within (a : Nat) : a < rangeEnd a := Nat.lt_two_pow_self

theorem enoughFor {a y : Nat} (ha : 256 ≤ a) (hy : 2^(2^(2^a)) ≤ y) :
    layers (rangeEnd a) + 200030 ≤ y :=
  Nat.le_trans (triple (Nat.le_trans ha (Nat.le_of_lt (within a)))) hy

theorem enough : layers (rangeEnd hundredSixthEntry) + 200030 ≤ first :=
  enoughFor hundredSixthLarge firstBound

end
end ReturnLaw.Transfer
