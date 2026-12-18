import DovetailFields

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open Fusion.Dot

theorem hasArrowsR : Knows.{9} (Fusion.arrows) 22 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasSpace.any s4
  have u3 := hasArrow.any s4
  have u4 := variableHere s2 Index
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := variableHere s3 Index
  have u8 := app99 u6 u7
  have u9 := app99 u2 u8
  have u10 := lam99 u9
  have u11 := app99 u1 u10
  have u12 := variableHere s1 Message
  have u13 := u12.pull Index
  have u14 := app99 u11 u13
  have u15 := lam99 u14
  have u16 := app99 u0 u15
  have u17 := variableHere home Message
  have u18 := u17.pull Message
  have u19 := app99 u16 u18
  have u20 := lam99 u19
  have u21 := lam99 u20
  refine Has.same u21 ?_
  intro c
  funext x y
  dsimp only [Fusion.arrows]
  cases x <;> cases y <;> rfl

theorem hasDecideAtR : Knows.{9} (Fusion.decideAt) 25 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasCondD.any s4
  have u2 := hasEqD.any s4
  have u3 := variableHere home Message
  have u4 := u3.pull Message
  have u5 := u4.pull Message
  have u6 := u5.pull Message
  have u7 := app99 u2 u6
  have u8 := hasTest.any s4
  have u9 := hasYes.any s4
  have u10 := app09 u8 u9
  have u11 := app90 u7 u10
  have u12 := app09 u1 u11
  have u13 := variableHere s2 Message
  have u14 := u13.pull Message
  have u15 := app99 u12 u14
  have u16 := variableHere s3 Message
  have u17 := app99 u15 u16
  have u18 := lam99 u17
  have u19 := lam99 u18
  have u20 := app99 u0 u19
  have u21 := variableHere s1 Message
  have u22 := app99 u20 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  refine Has.same u24 ?_
  intro c
  funext x y
  dsimp only [Fusion.decideAt]
  cases y <;> rfl

theorem hasBindR : Knows.{9} (Fusion.bind) 51 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnpair.any s3
  let s4 := extend s3 Message
  let s5 := extend s4 Message
  have u1 := hasUnspace.any s5
  let s6 := extend s5 Index
  have u2 := hasUnspace.any s6
  let s7 := extend s6 Index
  have u3 := hasRealize.any s7
  have u4 := variableHere s5 Index
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := variableHere s6 Index
  have u8 := app99 u6 u7
  let s8 := extend s7 Message
  have u9 := variableHere s1 ((List Message) → Message)
  have u10 := u9.pull (List Message)
  have u11 := u10.pull Message
  have u12 := u11.pull Message
  have u13 := u12.pull Index
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := hasConsD.any s8
  have u17 := variableHere s7 Message
  have u18 := app99 u16 u17
  have u19 := variableHere s2 (List Message)
  have u20 := u19.pull Message
  have u21 := u20.pull Message
  have u22 := u21.pull Index
  have u23 := u22.pull Index
  have u24 := u23.pull Message
  have u25 := app99 u18 u24
  have u26 := app99 u15 u25
  have u27 := lam99 u26
  have u28 := app99 u8 u27
  have u29 := lam99 u28
  have u30 := app99 u2 u29
  have u31 := variableHere s4 Message
  have u32 := u31.pull Index
  have u33 := app99 u30 u32
  have u34 := lam99 u33
  have u35 := app99 u1 u34
  have u36 := variableHere s3 Message
  have u37 := u36.pull Message
  have u38 := app99 u35 u37
  have u39 := lam99 u38
  have u40 := lam99 u39
  have u41 := app99 u0 u40
  have u42 := variableHere home ((List Message) → Message)
  have u43 := u42.pull ((List Message) → Message)
  have u44 := u43.pull (List Message)
  have u45 := app99 u44 u19
  have u46 := app99 u41 u45
  have u47 := lam99 u46
  have u48 := lam99 u47
  have u49 := lam99 u48
  refine Has.same u49 ?_
  intro c
  funext f g s
  dsimp only [Fusion.bind]
  cases f s with
  | pair x y => cases x <;> cases y <;> rfl
  | _ => rfl

theorem hasEvaluateR : Knows.{9} (Fusion.evaluate) 39 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasUnval.any s5
  let s6 := extend s5 Index
  let s7 := extend s6 Message
  have u3 := hasApplyTm.any s7
  have u4 := variableHere s5 Index
  have u5 := u4.pull Message
  have u6 := app99 u3 u5
  have u7 := variableHere s4 Index
  have u8 := u7.pull Index
  have u9 := u8.pull Message
  have u10 := app99 u6 u9
  have u11 := variableHere s3 Message
  have u12 := u11.pull Index
  have u13 := u12.pull Index
  have u14 := u13.pull Message
  have u15 := app99 u10 u14
  have u16 := variableHere s6 Message
  have u17 := app99 u15 u16
  have u18 := lam99 u17
  have u19 := lam99 u18
  have u20 := app99 u2 u19
  have u21 := variableHere s1 Message
  have u22 := u21.pull Message
  have u23 := u22.pull Message
  have u24 := u23.pull Index
  have u25 := app99 u20 u24
  have u26 := lam99 u25
  have u27 := app99 u1 u26
  have u28 := variableHere s2 Message
  have u29 := u28.pull Message
  have u30 := app99 u27 u29
  have u31 := lam99 u30
  have u32 := lam99 u31
  have u33 := app99 u0 u32
  have u34 := variableHere home Message
  have u35 := u34.pull Message
  have u36 := app99 u33 u35
  have u37 := lam99 u36
  have u38 := lam99 u37
  refine Has.same u38 ?_
  intro c
  funext d y
  dsimp only [Fusion.evaluate]
  cases d with
  | pair t z =>
    cases t with
    | space B =>
      cases y with
      | point x => exact actPoint x z
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem hasEveryR : Knows.{9} (Fusion.every) 37 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u1 := hasTest.any s4
  have u2 := hasAll.any s4
  have u3 := variableHere s3 Index
  have u4 := app99 u2 u3
  let s5 := extend s4 Message
  have u5 := hasEqD.any s5
  have u6 := variableHere s1 ((List Message) → Message)
  have u7 := u6.pull (List Message)
  have u8 := u7.pull Index
  have u9 := u8.pull Message
  have u10 := hasConsD.any s5
  have u11 := variableHere s4 Message
  have u12 := app99 u10 u11
  have u13 := variableHere s2 (List Message)
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := app99 u12 u15
  have u17 := app99 u9 u16
  have u18 := app99 u5 u17
  have u19 := hasTest.any s5
  have u20 := hasYes.any s5
  have u21 := app09 u19 u20
  have u22 := app90 u18 u21
  have u23 := lam90 u22
  have u24 := app90 u4 u23
  have u25 := app09 u1 u24
  have u26 := lam99 u25
  have u27 := app99 u0 u26
  have u28 := variableHere home ((List Message) → Message)
  have u29 := u28.pull ((List Message) → Message)
  have u30 := u29.pull (List Message)
  have u31 := app99 u30 u13
  have u32 := app99 u27 u31
  have u33 := lam99 u32
  have u34 := lam99 u33
  have u35 := lam99 u34
  refine Has.same u35 ?_
  intro c
  funext f g s
  dsimp only [Fusion.every]
  cases f s <;> rfl

theorem hasSingletonR : Knows.{9} (Fusion.singleton) 35 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u1 := hasPick.any s4
  have u2 := variableHere s3 Index
  have u3 := app99 u1 u2
  let s5 := extend s4 Message
  have u4 := hasEqD.any s5
  have u5 := variableHere s1 ((List Message) → Message)
  have u6 := u5.pull (List Message)
  have u7 := u6.pull Index
  have u8 := u7.pull Message
  have u9 := hasConsD.any s5
  have u10 := variableHere s4 Message
  have u11 := app99 u9 u10
  have u12 := variableHere s2 (List Message)
  have u13 := u12.pull Index
  have u14 := u13.pull Message
  have u15 := app99 u11 u14
  have u16 := app99 u8 u15
  have u17 := app99 u4 u16
  have u18 := hasTest.any s5
  have u19 := hasYes.any s5
  have u20 := app09 u18 u19
  have u21 := app90 u17 u20
  have u22 := lam90 u21
  have u23 := app99 u3 u22
  have u24 := lam99 u23
  have u25 := app99 u0 u24
  have u26 := variableHere home ((List Message) → Message)
  have u27 := u26.pull ((List Message) → Message)
  have u28 := u27.pull (List Message)
  have u29 := app99 u28 u12
  have u30 := app99 u25 u29
  have u31 := lam99 u30
  have u32 := lam99 u31
  have u33 := lam99 u32
  refine Has.same u33 ?_
  intro c
  funext f g s
  dsimp only [Fusion.singleton]
  cases f s <;> rfl

end
end Dovetail.Code
