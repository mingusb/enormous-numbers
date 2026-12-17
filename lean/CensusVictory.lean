import CensusBound

namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetyThirdScreen : Census.Screen Census.empty Census.experiment 2560 :=
  Census.testFits

theorem ninetyThirdSample :
    Census.panel (Census.paired (Kinetic.pulse (Kinetic.pulse ninetySecondEntry))) :=
  Census.response

theorem ninetyThirdExact :
    Census.shattered Census.panel ninetyThirdEntry ∧
    ∀ n, Census.shattered Census.panel n → n ≤ ninetyThirdEntry :=
  Census.exactCapacity

theorem ninetyThirdClock :
    Kinetic.pulse (Kinetic.pulse ninetySecondEntry) ≤ ninetyThirdEntry :=
  Census.containsClock

theorem ninetyThirdBound {x} (w : fits x ninetySecondEntry) :
    2^(step (Summit.count Summit.rank93) x) < ninetyThirdEntry :=
  Nat.lt_of_lt_of_le (Summit.measured w) ninetyThirdClock

theorem Summit.transfer93 {x} (w : fits x ninetySecondEntry) :
    fits (step (count rank93) x) ninetyThirdEntry ∧
    step (count rank93) x < ninetyThirdEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (ninetyThirdBound w)
  have v := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank93 w.1)
  exact ⟨⟨Nat.le_of_lt v,Nat.le_of_lt u⟩,u⟩

namespace PlotScale
theorem ninetyThirdJump :
    repeatOp unit (Summit.count Summit.rank93 ninetySecondEntry) ninetySecondEntry < ninetyThirdEntry :=
  (Summit.transfer93 ⟨ninetySecondLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyThirdWins : ninetySecondEntry < ninetyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetySecondLarge))
    (Fresh.single ninetySecondLarge PlotScale.ninetyThirdJump)

theorem ninetyThirdWider : Altitude.Wider ninetyFirstEntry ninetySecondEntry ninetyThirdEntry :=
  Fresh.shift ninetyFirstLarge ninetySecondWins (Fresh.single ninetySecondLarge PlotScale.ninetyThirdJump)

theorem ninetyThirdLarge : 256 ≤ ninetyThirdEntry :=
  Nat.le_trans ninetySecondLarge (Nat.le_of_lt ninetyThirdWins)

end
end TreeColors
