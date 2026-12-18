import DovetailTests

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open Fusion.Dot

theorem hasPairSpaceR : Knows.{9} (Fusion.pairSpace) 22 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasSpace.any s4
  have u3 := hasProd.any s4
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
  dsimp only [Fusion.pairSpace]
  cases x <;> cases y <;> rfl

theorem hasPairPointR : Knows.{9} (Fusion.pairPoint) 32 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasUnval.any s4
  let s5 := extend s4 Index
  let s6 := extend s5 Message
  have u2 := hasJoin.any s6
  have u3 := variableHere s2 Index
  have u4 := u3.pull Message
  have u5 := u4.pull Index
  have u6 := u5.pull Message
  have u7 := app99 u2 u6
  have u8 := variableHere s4 Index
  have u9 := u8.pull Message
  have u10 := app99 u7 u9
  have u11 := variableHere s3 Message
  have u12 := u11.pull Index
  have u13 := u12.pull Message
  have u14 := app99 u10 u13
  have u15 := variableHere s5 Message
  have u16 := app99 u14 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  have u19 := app99 u1 u18
  have u20 := variableHere s1 Message
  have u21 := u20.pull Index
  have u22 := u21.pull Message
  have u23 := app99 u19 u22
  have u24 := lam99 u23
  have u25 := lam99 u24
  have u26 := app99 u0 u25
  have u27 := variableHere home Message
  have u28 := u27.pull Message
  have u29 := app99 u26 u28
  have u30 := lam99 u29
  have u31 := lam99 u30
  refine Has.same u31 ?_
  intro c
  funext x y
  dsimp only [Fusion.pairPoint]
  cases x <;> cases y <;> try rfl
  simp only [byValue,join,opened]

theorem hasSplitfirst : Knows.{9} (Fusion.splitPoint true) 45 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasUnspace.any s5
  let s6 := extend s5 Index
  have u3 := hasApplyTm.any s6
  have u4 := hasProd.any s6
  have u5 := variableHere s4 Index
  have u6 := u5.pull Index
  have u7 := app99 u4 u6
  have u8 := variableHere s5 Index
  have u9 := app99 u7 u8
  have u10 := app99 u3 u9
  have u11 := app99 u10 u6
  have u12 := hasFirst.any s6
  have u13 := app99 u12 u6
  have u14 := app99 u13 u8
  have u15 := app99 u11 u14
  have u16 := variableHere s1 Message
  have u17 := u16.pull Message
  have u18 := u17.pull Message
  have u19 := u18.pull Index
  have u20 := u19.pull Index
  have u21 := app99 u15 u20
  have u22 := lam99 u21
  have u23 := app99 u2 u22
  have u24 := variableHere s3 Message
  have u25 := u24.pull Index
  have u26 := app99 u23 u25
  have u27 := lam99 u26
  have u28 := app99 u1 u27
  have u29 := variableHere s2 Message
  have u30 := u29.pull Message
  have u31 := app99 u28 u30
  have u32 := lam99 u31
  have u33 := lam99 u32
  have u34 := app99 u0 u33
  have u35 := variableHere home Message
  have u36 := u35.pull Message
  have u37 := app99 u34 u36
  have u38 := lam99 u37
  have u39 := lam99 u38
  refine Has.same u39 ?_
  intro c
  funext x y
  dsimp only [Fusion.splitPoint]
  cases x with
  | pair u v =>
    cases u <;> cases v <;> try rfl
    exact act (@Prod.fst _ _) y
  | _ => rfl

theorem hasSplitsecond : Knows.{9} (Fusion.splitPoint false) 44 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasUnspace.any s5
  let s6 := extend s5 Index
  have u3 := hasApplyTm.any s6
  have u4 := hasProd.any s6
  have u5 := variableHere s4 Index
  have u6 := u5.pull Index
  have u7 := app99 u4 u6
  have u8 := variableHere s5 Index
  have u9 := app99 u7 u8
  have u10 := app99 u3 u9
  have u11 := app99 u10 u8
  have u12 := hasSecond.any s6
  have u13 := app99 u12 u6
  have u14 := app99 u13 u8
  have u15 := app99 u11 u14
  have u16 := variableHere s1 Message
  have u17 := u16.pull Message
  have u18 := u17.pull Message
  have u19 := u18.pull Index
  have u20 := u19.pull Index
  have u21 := app99 u15 u20
  have u22 := lam99 u21
  have u23 := app99 u2 u22
  have u24 := variableHere s3 Message
  have u25 := u24.pull Index
  have u26 := app99 u23 u25
  have u27 := lam99 u26
  have u28 := app99 u1 u27
  have u29 := variableHere s2 Message
  have u30 := u29.pull Message
  have u31 := app99 u28 u30
  have u32 := lam99 u31
  have u33 := lam99 u32
  have u34 := app99 u0 u33
  have u35 := variableHere home Message
  have u36 := u35.pull Message
  have u37 := app99 u34 u36
  have u38 := lam99 u37
  have u39 := lam99 u38
  refine Has.same u39 ?_
  intro c
  funext x y
  dsimp only [Fusion.splitPoint]
  cases x with
  | pair u v =>
    cases u <;> cases v <;> try rfl
    exact act (@Prod.snd _ _) y
  | _ => rfl

theorem hasChainSpaceR : Knows.{9} (Fusion.chainSpace) 11 := by
  let s1 := extend home Message
  have u0 := hasUnspace.any s1
  let s2 := extend s1 Index
  have u1 := hasSpace.any s2
  have u2 := hasList.any s2
  have u3 := variableHere s1 Index
  have u4 := app99 u2 u3
  have u5 := app99 u1 u4
  have u6 := lam99 u5
  have u7 := app99 u0 u6
  have u8 := variableHere home Message
  have u9 := app99 u7 u8
  have u10 := lam99 u9
  refine Has.same u10 ?_
  intro c
  funext x
  dsimp only [Fusion.chainSpace]
  cases x <;> rfl

theorem hasEmptyR : Knows.{9} (Fusion.empty) 3 := by
  have u0 := hasUnspace.any home
  have u1 := hasEmpty.any home
  have u2 := app99 u0 u1
  refine Has.same u2 ?_
  intro c
  funext x
  dsimp only [Fusion.empty]
  cases x <;> rfl

theorem hasInsertR : Knows.{9} (Fusion.insert) 31 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasApplyTm.any s4
  have u2 := hasList.any s4
  have u3 := variableHere s2 Index
  have u4 := u3.pull Message
  have u5 := app99 u2 u4
  have u6 := app99 u1 u5
  have u7 := app99 u6 u5
  have u8 := hasPrepend.any s4
  have u9 := app99 u8 u4
  have u10 := variableHere s3 Message
  have u11 := app99 u9 u10
  have u12 := app99 u7 u11
  have u13 := variableHere s1 Message
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := app99 u12 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  have u19 := app99 u0 u18
  have u20 := variableHere home Message
  have u21 := u20.pull Message
  have u22 := app99 u19 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  refine Has.same u24 ?_
  intro c
  funext x y
  dsimp only [Fusion.insert]
  cases x with
  | point a =>
    simp only [byValue,prepend,opened]
    exact act (List.cons a) y
  | _ => rfl

theorem hasCutR : Knows.{9} (Fusion.cut) 14 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasRel.any s3
  have u2 := variableHere s2 Index
  have u3 := app99 u1 u2
  have u4 := variableHere s1 Message
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := lam99 u6
  have u8 := app99 u0 u7
  have u9 := variableHere home Message
  have u10 := u9.pull Message
  have u11 := app99 u8 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  refine Has.same u13 ?_
  intro c
  funext x p
  dsimp only [Fusion.cut]
  cases x with
  | space a => simp only [bySpace,restrict,sameRead]
  | _ => rfl

theorem hasSelectR : Knows.{9} (Fusion.select) 19 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasCheck.any s4
  have u2 := variableHere s2 Index
  have u3 := u2.pull Message
  have u4 := app99 u1 u3
  have u5 := variableHere home Message
  have u6 := u5.pull Message
  have u7 := u6.pull Index
  have u8 := u7.pull Message
  have u9 := app99 u4 u8
  have u10 := variableHere s3 Message
  have u11 := app99 u9 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  have u14 := app99 u0 u13
  have u15 := variableHere s1 Message
  have u16 := app99 u14 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  refine Has.same u18 ?_
  intro c
  funext p x
  dsimp only [Fusion.select]
  cases x with
  | point a => simp only [byValue,constrain,opened,sameRead]
  | _ => rfl

theorem hasForgetR : Knows.{9} (Fusion.forget) 26 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasProject.any s5
  have u3 := variableHere s4 Index
  have u4 := app99 u2 u3
  have u5 := variableHere s3 Message
  have u6 := u5.pull Index
  have u7 := app99 u4 u6
  have u8 := variableHere s1 Message
  have u9 := u8.pull Message
  have u10 := u9.pull Message
  have u11 := u10.pull Index
  have u12 := app99 u7 u11
  have u13 := lam99 u12
  have u14 := app99 u1 u13
  have u15 := variableHere s2 Message
  have u16 := u15.pull Message
  have u17 := app99 u14 u16
  have u18 := lam99 u17
  have u19 := lam99 u18
  have u20 := app99 u0 u19
  have u21 := variableHere home Message
  have u22 := u21.pull Message
  have u23 := app99 u20 u22
  have u24 := lam99 u23
  have u25 := lam99 u24
  refine Has.same u25 ?_
  intro c
  funext x y
  dsimp only [Fusion.forget]
  cases x with
  | pair v p =>
    cases v with
    | space A => simp only [byPair,bySpace,project,sameRead]
    | _ => rfl
  | _ => rfl

end
end Dovetail.Code
