import DovetailRank

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open TreeColors

theorem hasRpt : Knows.{0} (@repeatOp Nat) 19 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  let s3 := extend s2 Nat
  have u0 := hasLoopN.any s3
  have u1 := variableHere s2 Nat
  have u2 := app00 u0 u1
  let s4 := extend s3 Nat
  have u3 := variableHere home (Nat → Nat)
  have u4 := u3.pull Nat
  have u5 := u4.pull Nat
  have u6 := u5.pull Nat
  have u7 := u6.pull Nat
  have u8 := variableHere s4 Nat
  have u9 := app00 u7 u8
  have u10 := lam00 u9
  have u11 := lam00 u10
  have u12 := app00 u2 u11
  have u13 := variableHere s1 Nat
  have u14 := u13.pull Nat
  have u15 := app00 u12 u14
  have u16 := lam00 u15
  have u17 := lam00 u16
  have u18 := lam00 u17
  refine Has.same.{0,_} u18 ?_
  intro _
  funext f j x
  induction j with
  | zero => rfl
  | succ i ih => rw [repeatOp,loop,ih]

theorem hasRptR : Knows.{0} (@repeatOp (Nat → Nat)) 19 := by
  let s1 := extend home ((Nat → Nat) → Nat → Nat)
  let s2 := extend s1 Nat
  let s3 := extend s2 (Nat → Nat)
  have u0 := hasLoopR.any s3
  have u1 := variableHere s2 (Nat → Nat)
  have u2 := app00 u0 u1
  let s4 := extend s3 Nat
  have u3 := variableHere home ((Nat → Nat) → Nat → Nat)
  have u4 := u3.pull Nat
  have u5 := u4.pull (Nat → Nat)
  have u6 := u5.pull Nat
  have u7 := u6.pull (Nat → Nat)
  have u8 := variableHere s4 (Nat → Nat)
  have u9 := app00 u7 u8
  have u10 := lam00 u9
  have u11 := lam00 u10
  have u12 := app00 u2 u11
  have u13 := variableHere s1 Nat
  have u14 := u13.pull (Nat → Nat)
  have u15 := app00 u12 u14
  have u16 := lam00 u15
  have u17 := lam00 u16
  have u18 := lam00 u17
  refine Has.same.{0,_} u18 ?_
  intro _
  funext f j x
  induction j with
  | zero => rfl
  | succ i ih => rw [repeatOp,loop,ih]

theorem hasUp : Knows.{0} (TreeColors.arrows) 36 := by
  let s1 := extend home Nat
  have u0 := hasLoopR.any s1
  have u1 := hasMul.any s1
  have u2 := variableHere home Nat
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  let s2 := extend s1 Nat
  let s3 := extend s2 (Nat → Nat)
  let s4 := extend s3 Nat
  have u5 := hasRpt.any s4
  have u6 := variableHere s2 (Nat → Nat)
  have u7 := u6.pull Nat
  have u8 := app00 u5 u7
  have u9 := variableHere s3 Nat
  have u10 := app00 u8 u9
  have u11 := hasOne.any s4
  have u12 := app00 u10 u11
  have u13 := lam00 u12
  have u14 := lam00 u13
  have u15 := lam00 u14
  have u16 := app00 u4 u15
  have u17 := lam00 u16
  refine Has.same.{0,_} u17 ?_
  intro _
  funext a i
  induction i with
  | zero => rfl
  | succ j ih => rw [TreeColors.arrows,loop,ih]

theorem hasKnuthK : Knows.{0} (fun x => TreeColors.arrows x x x) 43 := by
  let s1 := extend home Nat
  have u0 := hasUp.any s1
  have u1 := variableHere home Nat
  have u2 := app00 u0 u1
  have u3 := app00 u2 u1
  have u4 := app00 u3 u1
  have u5 := lam00 u4
  exact u5

theorem hasUnit : Knows.{0} (PlotScale.unit) 47 := by
  let s1 := extend home Nat
  have u0 := hasUp.any s1
  have u1 := variableHere home Nat
  have u2 := app00 u0 u1
  have u3 := hasSub.any s1
  have u4 := app00 u3 u1
  have u5 := hasTwo.any s1
  have u6 := app00 u4 u5
  have u7 := app00 u2 u6
  have u8 := app00 u7 u1
  have u9 := lam00 u8
  exact u9

theorem hasF0 : Knows.{0} (ArrowRows.F) 72 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasUnit.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := app00 u4 u3
  have u6 := lam00 u5
  exact u6

theorem hasQ0 : Knows.{0} (ArrowRows.Q) 120 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasUnit.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u1 u3
  have u5 := app00 u2 u4
  have u6 := app00 u5 u3
  have u7 := lam00 u6
  exact u7

theorem hasZ0 : Knows.{0} (ArrowRows.Z) 147 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasQ0.any s1
  have u2 := app00 u0 u1
  have u3 := hasInc.any s1
  have u4 := variableHere home Nat
  have u5 := app00 u3 u4
  have u6 := app00 u2 u5
  have u7 := app00 u6 u4
  have u8 := lam00 u7
  exact u8

theorem hasY0 : Knows.{0} (ArrowRows.Y) 245 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasF0.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := hasZ0.any s1
  have u6 := app00 u5 u3
  have u7 := app00 u4 u6
  have u8 := lam00 u7
  exact u8

theorem hasStepR : Knows.{0} (ArrowRows.step) 76 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  have u0 := hasRpt.any s2
  have u1 := hasUnit.any s2
  have u2 := app00 u0 u1
  have u3 := variableHere home (Nat → Nat)
  have u4 := u3.pull Nat
  have u5 := variableHere s1 Nat
  have u6 := app00 u4 u5
  have u7 := app00 u2 u6
  have u8 := app00 u7 u5
  have u9 := lam00 u8
  have u10 := lam00 u9
  exact u10

theorem hasTier : Knows.{0} (Altitude.tier) 34 := by
  let s1 := extend home (Nat → Nat)
  have u0 := hasLoopR.any s1
  have u1 := variableHere home (Nat → Nat)
  have u2 := app00 u0 u1
  let s2 := extend s1 Nat
  let s3 := extend s2 (Nat → Nat)
  let s4 := extend s3 Nat
  have u3 := hasRpt.any s4
  have u4 := variableHere s2 (Nat → Nat)
  have u5 := u4.pull Nat
  have u6 := app00 u3 u5
  have u7 := variableHere s3 Nat
  have u8 := app00 u6 u7
  have u9 := app00 u8 u7
  have u10 := lam00 u9
  have u11 := lam00 u10
  have u12 := lam00 u11
  have u13 := app00 u2 u12
  have u14 := lam00 u13
  refine Has.same.{0,_} u14 ?_
  intro _
  funext a i
  induction i with
  | zero => rfl
  | succ j ih => rw [Altitude.tier,loop,ih]

theorem hasEight : Knows.{0} ((8:Nat)) 7 := by
  have u0 := hasPow.any home
  have u1 := hasTwo.any home
  have u2 := app00 u0 u1
  have u3 := hasInc.any home
  have u4 := app00 u3 u1
  have u5 := app00 u2 u4
  exact u5

theorem hasScale : Knows.{0} (Altitude.scale) 302 := by
  have u0 := hasLoopR.any home
  have u1 := hasY0.any home
  have u2 := app00 u0 u1
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Nat)
  let s3 := extend s2 Nat
  have u3 := hasTier.any s3
  have u4 := variableHere s1 (Nat → Nat)
  have u5 := u4.pull Nat
  have u6 := app00 u3 u5
  have u7 := hasDiv.any s3
  have u8 := variableHere s2 Nat
  have u9 := app00 u7 u8
  have u10 := hasEight.any s3
  have u11 := app00 u9 u10
  have u12 := app00 u6 u11
  have u13 := app00 u12 u8
  have u14 := lam00 u13
  have u15 := lam00 u14
  have u16 := lam00 u15
  have u17 := app00 u2 u16
  refine Has.same.{0,_} u17 ?_
  intro _
  funext i
  induction i with
  | zero => rfl
  | succ j ih => rw [Altitude.scale,loop,ih];rfl

theorem hasCount : Knows.{0} (Summit.count) 311 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  have u0 := hasScale.any s2
  have u1 := variableHere home (Nat → Nat)
  have u2 := u1.pull Nat
  have u3 := variableHere s1 Nat
  have u4 := app00 u2 u3
  have u5 := app00 u0 u4
  have u6 := app00 u5 u3
  have u7 := lam00 u6
  have u8 := lam00 u7
  exact u8

theorem hasFourK : Knows.{0} ((4096:Nat)) 19 := by
  have u0 := hasPow.any home
  have u1 := hasTwo.any home
  have u2 := app00 u0 u1
  have u3 := hasAdd.any home
  have u4 := hasEight.any home
  have u5 := app00 u3 u4
  have u6 := hasMul.any home
  have u7 := app00 u6 u1
  have u8 := app00 u7 u1
  have u9 := app00 u5 u8
  have u10 := app00 u2 u9
  exact u10

theorem hasRank : Knows.{0} (Summit.rank106) 6446 := by
  let s1 := extend home Nat
  have u0 := hasMass.any s1
  have u1 := hasOne.any s1
  have u2 := app00 u0 u1
  have u3 := hasAdd.any s1
  have u4 := variableHere home Nat
  have u5 := app00 u3 u4
  have u6 := hasFourK.any s1
  have u7 := app00 u5 u6
  have u8 := app00 u2 u7
  have u9 := lam00 u8
  exact u9

theorem hasCharged : Knows.{0} (ArrowRows.step (Summit.count Summit.rank106)) 6835 := by
  have u0 := hasStepR.any home
  have u1 := hasCount.any home
  have u2 := hasRank.any home
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  exact u4

theorem hasUpper : Knows.{0} (Fusion.upper) 23 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  have u0 := hasLoopN.any s2
  have u1 := hasZero.any s2
  have u2 := app00 u0 u1
  let s3 := extend s2 Nat
  let s4 := extend s3 Nat
  have u3 := hasMax.any s4
  have u4 := variableHere s3 Nat
  have u5 := app00 u3 u4
  have u6 := variableHere home (Nat → Nat)
  have u7 := u6.pull Nat
  have u8 := u7.pull Nat
  have u9 := u8.pull Nat
  have u10 := variableHere s2 Nat
  have u11 := u10.pull Nat
  have u12 := app00 u9 u11
  have u13 := app00 u5 u12
  have u14 := lam00 u13
  have u15 := lam00 u14
  have u16 := app00 u2 u15
  have u17 := hasInc.any s2
  have u18 := variableHere s1 Nat
  have u19 := app00 u17 u18
  have u20 := app00 u16 u19
  have u21 := lam00 u20
  have u22 := lam00 u21
  refine Has.same.{0,_} u22 ?_
  intro _
  funext f x
  have p : ∀ j, loop 0 (fun i r : Nat => max r (f i)) j = Fusion.scan f j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Fusion.scan,loop,ih]
  exact p _

theorem hasWindow : Knows.{0} (Fusion.upper (ArrowRows.step (Summit.count Summit.rank106)) hundredFifthEntry) 13577 := by
  have u0 := hasUpper.any home
  have u1 := hasCharged.any home
  have u2 := app00 u0 u1
  have u3 := hasR105.any home
  have u4 := app00 u2 u3
  exact u4

end
end Dovetail.Code
