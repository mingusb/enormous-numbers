import DovetailLadder

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open TreeColors TreeColors.Horizon Canopy.Witness
attribute [local irreducible] hundredFifthEntry

theorem hasTen : Knows.{0} ((10 : Nat)) 11 := by
  have u0 := hasAdd.any home
  have u1 := hasTwo.any home
  have u2 := app00 u0 u1
  have u3 := hasEight.any home
  have u4 := app00 u2 u3
  exact u4

theorem hasTimes : Knows.{0} ((105 : Nat)) 35 := by
  have u0 := hasInc.any home
  have u1 := hasAdd.any home
  have u2 := hasMul.any home
  have u3 := hasTen.any home
  have u4 := app00 u2 u3
  have u5 := app00 u4 u3
  have u6 := app00 u1 u5
  have u7 := hasTwo.any home
  have u8 := app00 u1 u7
  have u9 := app00 u8 u7
  have u10 := app00 u6 u9
  have u11 := app00 u0 u10
  exact u11

theorem hasRung : Knows.{0} (rung) 1442 := by
  have u0 := hasTier.any home
  have u1 := hasFinish.any home
  have u2 := app00 u0 u1
  exact u2

theorem hasReach : Knows.{0} (reach) 1447 := by
  let s1 := extend home Nat
  have u0 := hasRung.any s1
  have u1 := variableHere home Nat
  have u2 := app00 u0 u1
  have u3 := app00 u2 u1
  have u4 := lam00 u3
  exact u4

theorem hasRush : Knows.{0} (rush) 68 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasKnuthK.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := app00 u4 u3
  have u6 := lam00 u5
  exact u6

theorem hasDistance : Knows.{0} (distance) 1519 := by
  let s1 := extend home Nat
  have u0 := hasReach.any s1
  have u1 := hasRush.any s1
  have u2 := variableHere home Nat
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  have u5 := lam00 u4
  exact u5

theorem hasSpan : Knows.{0} (Horizon.span) 1580 := by
  let s1 := extend home Nat
  have u0 := hasMul.any s1
  have u1 := hasTimes.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := app00 u0 u4
  have u6 := hasPow.any s1
  have u7 := hasTen.any s1
  have u8 := app00 u6 u7
  have u9 := hasInc.any s1
  have u10 := hasDistance.any s1
  have u11 := app00 u10 u3
  have u12 := app00 u9 u11
  have u13 := app00 u8 u12
  have u14 := app00 u5 u13
  have u15 := lam00 u14
  exact u15

theorem hasCapacity : Knows.{0} (Horizon.span hundredFifthEntry) 8298 := by
  have u0 := hasSpan.any home
  have u1 := hasR105.any home
  have u2 := app00 u0 u1
  exact u2

end
end Dovetail.Code
