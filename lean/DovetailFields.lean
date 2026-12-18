import DovetailTranslation

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open Fusion.Dot

theorem hasOneP : Knows.{9} (Fusion.one) 4 := by
  have u0 := variableHere home Message
  have u1 := u0.pull (List Message)
  have u2 := lam99 u1
  have u3 := lam99 u2
  exact u3

theorem hasEmit : Knows.{9} (Fusion.emit) 11 := by
  let s1 := extend home Message
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 ((List Message) → Message)
  have u0 := hasOneP.any s3
  have u1 := variableHere home Message
  have u2 := u1.pull ((List Message) → Message)
  have u3 := u2.pull ((List Message) → Message)
  have u4 := app99 u0 u3
  have u5 := lam99 u4
  have u6 := lam99 u5
  have u7 := lam99 u6
  exact u7

theorem hasTouch : Knows.{9} (Fusion.touch) 14 := by
  let s1 := extend home (Message → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 ((List Message) → Message)
  have u0 := variableHere home (Message → Message)
  have u1 := u0.pull ((List Message) → Message)
  have u2 := u1.pull ((List Message) → Message)
  have u3 := u2.pull (List Message)
  have u4 := variableHere s1 ((List Message) → Message)
  have u5 := u4.pull ((List Message) → Message)
  have u6 := u5.pull (List Message)
  have u7 := variableHere s3 (List Message)
  have u8 := app99 u6 u7
  have u9 := app99 u3 u8
  have u10 := lam99 u9
  have u11 := lam99 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  exact u13

theorem hasCross : Knows.{9} (Fusion.cross) 19 := by
  let s1 := extend home (Message → Message → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 ((List Message) → Message)
  have u0 := variableHere home (Message → Message → Message)
  have u1 := u0.pull ((List Message) → Message)
  have u2 := u1.pull ((List Message) → Message)
  have u3 := u2.pull (List Message)
  have u4 := variableHere s1 ((List Message) → Message)
  have u5 := u4.pull ((List Message) → Message)
  have u6 := u5.pull (List Message)
  have u7 := variableHere s3 (List Message)
  have u8 := app99 u6 u7
  have u9 := app99 u3 u8
  have u10 := variableHere s2 ((List Message) → Message)
  have u11 := u10.pull (List Message)
  have u12 := app99 u11 u7
  have u13 := app99 u9 u12
  have u14 := lam99 u13
  have u15 := lam99 u14
  have u16 := lam99 u15
  have u17 := lam99 u16
  exact u17

theorem hasFirstR : Knows.{9} (Fusion.first) 8 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasHeadD.any s3
  have u1 := variableHere s2 (List Message)
  have u2 := app99 u0 u1
  have u3 := hasBlank.any s3
  have u4 := app99 u2 u3
  have u5 := lam99 u4
  have u6 := lam99 u5
  have u7 := lam99 u6
  exact u7

theorem hasShiftR : Knows.{9} (Fusion.shift) 10 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := variableHere home ((List Message) → Message)
  have u1 := u0.pull ((List Message) → Message)
  have u2 := u1.pull (List Message)
  have u3 := hasTailD.any s3
  have u4 := variableHere s2 (List Message)
  have u5 := app99 u3 u4
  have u6 := app99 u2 u5
  have u7 := lam99 u6
  have u8 := lam99 u7
  have u9 := lam99 u8
  exact u9

theorem hasInvD : Knows.{9} (Fusion.inverseTest) 12 := by
  let s1 := extend home Message
  have u0 := hasTest.any s1
  have u1 := hasNot.any s1
  have u2 := hasEqD.any s1
  have u3 := variableHere home Message
  have u4 := app99 u2 u3
  have u5 := hasYes.any s1
  have u6 := app09 u0 u5
  have u7 := app90 u4 u6
  have u8 := app00 u1 u7
  have u9 := app09 u0 u8
  have u10 := lam99 u9
  exact u10

theorem hasSameD : Knows.{9} (Fusion.same) 10 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasTest.any s2
  have u1 := hasEqD.any s2
  have u2 := variableHere home Message
  have u3 := u2.pull Message
  have u4 := app99 u1 u3
  have u5 := variableHere s1 Message
  have u6 := app90 u4 u5
  have u7 := app09 u0 u6
  have u8 := lam99 u7
  have u9 := lam99 u8
  exact u9

theorem hasByType : Knows.{9} (Fusion.onSpace) 19 := by
  let s1 := extend home (Index → Message)
  have u0 := hasTouch.any s1
  have u1 := hasUnspace.any s1
  have u2 := variableHere home (Index → Message)
  have u3 := app99 u1 u2
  have u4 := app99 u0 u3
  have u5 := lam99 u4
  refine Has.same u5 ?_
  intro c
  funext k a b j
  change bySpace k (a j) = _
  unfold Fusion.onSpace Fusion.touch
  cases a j <;> rfl

theorem hasByTwo : Knows.{9} (Fusion.onPair) 45 := by
  let s1 := extend home (Index → Index → Message)
  have u0 := hasCross.any s1
  let s2 := extend s1 Message
  let s3 := extend s2 Message
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasUnspace.any s4
  have u3 := variableHere home (Index → Index → Message)
  have u4 := u3.pull Message
  have u5 := u4.pull Message
  have u6 := u5.pull Index
  have u7 := u6.pull Index
  have u8 := variableHere s3 Index
  have u9 := u8.pull Index
  have u10 := app99 u7 u9
  have u11 := variableHere s4 Index
  have u12 := app99 u10 u11
  have u13 := lam99 u12
  have u14 := app99 u2 u13
  have u15 := variableHere s2 Message
  have u16 := u15.pull Index
  have u17 := app99 u14 u16
  have u18 := lam99 u17
  have u19 := app99 u1 u18
  have u20 := variableHere s1 Message
  have u21 := u20.pull Message
  have u22 := app99 u19 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  have u25 := app99 u0 u24
  have u26 := lam99 u25
  refine Has.same u26 ?_
  intro c
  funext k a b j
  unfold Fusion.onPair Fusion.cross
  dsimp only
  cases a j <;> cases b j <;> rfl

end
end Dovetail.Code
