import ClockCap

namespace Dovetail.Code
open Classical
noncomputable section

attribute [local irreducible] alphabet pools pages width depth

open TreeColors TreeColors.Horizon ReturnLaw.Transfer

theorem hasFourN : Knows.{0} ((4:Nat)) 5 := by
  have u0 := hasAdd.any home
  have u1 := hasTwo.any home
  have u2 := app00 u0 u1
  have u3 := app00 u2 u1
  exact u3

theorem hasJobsN : Knows.{0} (Dovetail.jobs) 48 := by
  let s1 := extend home Nat
  let s2 := extend s1 Nat
  have u0 := hasMul.any s2
  have u1 := hasPow.any s2
  have u2 := hasAdd.any s2
  have u3 := variableHere s1 Nat
  have u4 := app00 u0 u3
  have u5 := hasFourN.any s2
  have u6 := app00 u4 u5
  have u7 := app00 u2 u6
  have u8 := hasOne.any s2
  have u9 := app00 u7 u8
  have u10 := app00 u0 u9
  have u11 := app00 u10 u9
  have u12 := app00 u1 u11
  have u13 := app00 u12 u3
  have u14 := app00 u0 u13
  have u15 := hasTwo.any s2
  have u16 := app00 u1 u15
  have u17 := hasSub.any s2
  have u18 := variableHere home Nat
  have u19 := u18.pull Nat
  have u20 := app00 u17 u19
  have u21 := app00 u20 u3
  have u22 := app00 u16 u21
  have u23 := app00 u14 u22
  have u24 := lam00 u23
  have u25 := lam00 u24
  exact u25

theorem hasPrefixN : Knows.{0} (Dovetail.before) 61 := by
  let s1 := extend home Nat
  let s2 := extend s1 Nat
  have u0 := hasSum.any s2
  have u1 := hasMapNN.any s2
  have u2 := hasJobsN.any s2
  have u3 := variableHere home Nat
  have u4 := u3.pull Nat
  have u5 := app00 u2 u4
  have u6 := app00 u1 u5
  have u7 := hasRange.any s2
  have u8 := variableHere s1 Nat
  have u9 := app00 u7 u8
  have u10 := app00 u6 u9
  have u11 := app00 u0 u10
  have u12 := lam00 u11
  have u13 := lam00 u12
  exact u13

theorem hasAdmissions : Knows.{0} (Dovetail.admitted) 79 := by
  have u0 := hasLoopN.any home
  have u1 := hasZero.any home
  have u2 := app00 u0 u1
  let s1 := extend home Nat
  let s2 := extend s1 Nat
  have u3 := hasAdd.any s2
  have u4 := variableHere s1 Nat
  have u5 := app00 u3 u4
  have u6 := hasPrefixN.any s2
  have u7 := variableHere home Nat
  have u8 := u7.pull Nat
  have u9 := app00 u6 u8
  have u10 := hasInc.any s2
  have u11 := app00 u10 u8
  have u12 := app00 u9 u11
  have u13 := app00 u5 u12
  have u14 := lam00 u13
  have u15 := lam00 u14
  have u16 := app00 u2 u15
  refine Has.same.{0,_} u16 ?_
  intro _
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Dovetail.admitted,loop,ih]; rfl

theorem hasBitsN : Knows.{0} (Dovetail.size) 94 := by
  have u0 := hasLoopN.any home
  have u1 := hasZero.any home
  have u2 := app00 u0 u1
  let s1 := extend home Nat
  let s2 := extend s1 Nat
  have u3 := hasAdd.any s2
  have u4 := hasAdmissions.any s2
  have u5 := hasInc.any s2
  have u6 := variableHere home Nat
  have u7 := u6.pull Nat
  have u8 := app00 u5 u7
  have u9 := app00 u4 u8
  have u10 := app00 u3 u9
  have u11 := variableHere s1 Nat
  have u12 := app00 u10 u11
  have u13 := lam00 u12
  have u14 := lam00 u13
  have u15 := app00 u2 u14
  refine Has.same.{0,_} u15 ?_
  intro _
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Dovetail.size,loop,ih]; rfl

theorem hasBillN : Knows.{0} (allowance) 28 := by
  let s1 := extend home Nat
  have u0 := hasPow.any s1
  have u1 := hasTen.any s1
  have u2 := app00 u0 u1
  have u3 := hasMul.any s1
  have u4 := hasFourN.any s1
  have u5 := app00 u3 u4
  have u6 := variableHere home Nat
  have u7 := app00 u5 u6
  have u8 := app00 u3 u7
  have u9 := app00 u8 u6
  have u10 := app00 u2 u9
  have u11 := lam00 u10
  exact u11

theorem hasCeilingN : Knows.{0} (cap) 1544 := by
  let s1 := extend home Nat
  let s2 := extend s1 Nat
  have u0 := hasPow.any s2
  have u1 := hasTwo.any s2
  have u2 := app00 u0 u1
  have u3 := hasBitsN.any s2
  have u4 := hasFinish.any s2
  have u5 := hasMul.any s2
  have u6 := hasBillN.any s2
  have u7 := variableHere home Nat
  have u8 := u7.pull Nat
  have u9 := app00 u6 u8
  have u10 := app00 u5 u9
  have u11 := variableHere s1 Nat
  have u12 := app00 u10 u11
  have u13 := app00 u4 u12
  have u14 := app00 u3 u13
  have u15 := app00 u2 u14
  have u16 := lam00 u15
  have u17 := lam00 u16
  exact u17

end
end Dovetail.Code
