import FusionPromotion

namespace TreeColors
open Fusion Fusion.Bridge Canopy.Witness
noncomputable section

attribute [local irreducible] hundredFourthEntry hundredFifthEntry
  Fusion.Bridge.returns Canopy.Witness.K Fusion.scale Fusion.medium

def zeros105 := span Fusion.Bridge.returns hundredFourthEntry

theorem hundredFifthSpan :
    repeatOp K hundredFourthEntry hundredFourthEntry < span K hundredFourthEntry ∧
    span K hundredFourthEntry < zeros105 :=
  ⟨extra (Nat.le_refl _),stronger (Nat.le_refl _)⟩

theorem hundredFifthScale :
    (hundredFourthEntry+1) * (10^zeros105+1) < hundredFifthEntry := by
  have e := distanceReady.ap returning (Domain.num.fn Domain.num)
  exact Fusion.amplify (usable e (by unfold stepLimit;decide)) room

theorem hundredFifthDecimal :
    hundredFourthEntry * 10^zeros105 < hundredFifthEntry :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hundredFifthScale

theorem hundredFifthMargins :
    10^zeros105 < hundredFifthEntry - hundredFourthEntry ∧
    10^zeros105 < hundredFifthEntry / hundredFourthEntry := by
  have h := hundredFifthScale
  have a : 0 < hundredFourthEntry := Nat.lt_of_lt_of_le (by decide) hundredFourthLarge
  constructor
  · rw [Nat.succ_mul,Nat.mul_succ] at h
    omega
  apply (Nat.le_div_iff_mul_le a).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_of_lt h)

theorem hundredFifthArrowZeros :
    hundredFourthEntry * 10^(repeatOp K hundredFourthEntry hundredFourthEntry) <
      hundredFifthEntry :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt (Nat.lt_trans hundredFifthSpan.1 hundredFifthSpan.2)))) hundredFifthDecimal

end
end TreeColors
