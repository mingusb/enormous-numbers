import FusionAltitude

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

attribute [local irreducible] hundredThirdEntry hundredFourthEntry hundredFifthEntry
  Fusion.Bridge.index Fusion.scale Fusion.medium

namespace Summit

def rank105 := Fusion.Bridge.index

theorem doubleRow105 {x} (h : 256 ≤ x) : 2*step (count rank104) x < rank105 x := by
  have a : 4 ≤ step (count rank104) x :=
    Nat.le_trans (Nat.le_trans (by decide) h) (Nat.le_trans
      (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt (rowDoubles rank104 h)))
  exact Nat.lt_of_le_of_lt (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 4) a)) (squareBound _ a))
    (Fusion.Bridge.exceedsRow h)

theorem beyond105 {x} (h : 256 ≤ x) : step (count rank104) x < rank105 x :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (doubleRow105 h)

theorem higher105 : Higher rank104 rank105 := fun _ h =>
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (indexUnder rank104 h) (by decide)) (doubleRow105 h)

theorem measured105 {x} (w : fits x hundredFourthEntry) :
    2^(step (count rank105) x) < hundredFifthEntry := by
  have small : x ≤ Fusion.scale := Nat.le_trans w.2 (Nat.le_of_succ_le Fusion.room)
  have e := Fusion.usable Fusion.Bridge.chargeReady (by unfold Fusion.stepLimit;decide)
  have p := (Fusion.Path.begin x small).move e (Nat.le_refl _) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ _))
  have k : 1 ≤ Fusion.scale := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) Fusion.room
  exact Fusion.shield p k

theorem transfer105 {x} (w : fits x hundredFourthEntry) :
    fits (step (count rank105) x) hundredFifthEntry ∧
    step (count rank105) x < hundredFifthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured105 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank105 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem hundredFifthJump :
    repeatOp unit (Summit.count Summit.rank105 hundredFourthEntry) hundredFourthEntry <
      hundredFifthEntry :=
  (Summit.transfer105 ⟨hundredFourthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredFifthWins : hundredFourthEntry < hundredFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredFourthLarge))
    (Fresh.single hundredFourthLarge PlotScale.hundredFifthJump)

theorem hundredFifthWider : Altitude.Wider hundredThirdEntry hundredFourthEntry hundredFifthEntry :=
  Fresh.shift hundredThirdLarge hundredFourthWins (Fresh.single hundredFourthLarge PlotScale.hundredFifthJump)

theorem hundredFifthLarge : 256 ≤ hundredFifthEntry :=
  Nat.le_trans hundredFourthLarge (Nat.le_of_lt hundredFifthWins)

end
end TreeColors
