import FusionVictory
import FusionCounts

/-! The decimal comparison uses integer products and exact natural division.
Only the measuring stick refers to 104. The eight defining modules ending
in ColorCoagulation have no dependence on any earlier entry. -/

namespace TreeColors
open Canopy.Witness
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry zeros105 Canopy.Witness.K

/-- An exact integer certificate for the first digits of the rational ratio.
At every precision through zeros105 decimal places, truncation is zero. -/
theorem hundredFifthTruncation {d : Nat} (h : d ≤ zeros105) :
    hundredFourthEntry * 10^d / hundredFifthEntry = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) hundredFifthDecimal)

/-- Start at a, and repeat x ↦ x ↑^x x exactly a times. Even one more
decimal place after that many places still gives a zero truncation. -/
theorem hundredFifthShadow :
    let a := hundredFourthEntry
    let y := repeatOp (fun x => arrows x x x) a a
    0 < a ∧ a * 10^(y+1) < hundredFifthEntry ∧ a * 10^(y+1) / hundredFifthEntry = 0 := by
  have w : repeatOp K hundredFourthEntry hundredFourthEntry + 1 ≤ zeros105 :=
    Nat.lt_trans hundredFifthSpan.1 hundredFifthSpan.2
  have h := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) w)) hundredFifthDecimal
  unfold Canopy.Witness.K at h
  exact ⟨Nat.lt_of_lt_of_le (by decide) hundredFourthLarge,h,Nat.div_eq_of_lt h⟩

theorem hundredFifthCensus :
    Fusion.medium.length = 262 ∧
    (∀ u v n, (Fusion.cloud Fusion.medium u v n).length = Fusion.census n) :=
  ⟨Fusion.channelCount,Fusion.countCloud⟩

/-- Every eligible path, even with a different choice at every step,
obeys the same estimate for the final entry. -/
theorem hundredFifthUniform {k y : Nat} (p : Fusion.Path Fusion.scale k y)
    (h : k+1 ≤ Fusion.scale) :
    (hundredFourthEntry+1) * (10^y+1) < hundredFifthEntry :=
  p.decimals h (Nat.le_of_succ_le Fusion.room)

theorem hundredFifthOrigin :
    2^(Fusion.patterns Fusion.medium + hundredFourthEntry) < Fusion.scale :=
  Fusion.magnitude

end
end TreeColors
