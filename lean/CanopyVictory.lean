import CanopyMargin

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

attribute [local irreducible] hundredThirdEntry hundredFourthEntry Canopy.reserve

namespace Summit

theorem measured104 {x} (w : fits x hundredThirdEntry) :
    2^(step (count rank104) x) < hundredFourthEntry := by
  have h := Nat.lt_trans (provision104 w) ((Canopy.raisedIncome Canopy.growing).tall _)
  unfold hundredFourthEntry Canopy.value
  exact h

theorem transfer104 {x} (w : fits x hundredThirdEntry) :
    fits (step (count rank104) x) hundredFourthEntry ∧
    step (count rank104) x < hundredFourthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured104 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank104 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem hundredFourthJump :
    repeatOp unit (Summit.count Summit.rank104 hundredThirdEntry) hundredThirdEntry < hundredFourthEntry :=
  (Summit.transfer104 ⟨hundredThirdLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredFourthWins : hundredThirdEntry < hundredFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredThirdLarge))
    (Fresh.single hundredThirdLarge PlotScale.hundredFourthJump)

theorem hundredFourthWider : Altitude.Wider hundredSecondEntry hundredThirdEntry hundredFourthEntry :=
  Fresh.shift hundredSecondLarge hundredThirdWins (Fresh.single hundredThirdLarge PlotScale.hundredFourthJump)

theorem hundredFourthLarge : 256 ≤ hundredFourthEntry :=
  Nat.le_trans hundredThirdLarge (Nat.le_of_lt hundredFourthWins)

end
end TreeColors
