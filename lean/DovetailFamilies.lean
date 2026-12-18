import DovetailProducts

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open Fusion.Dot

theorem hasFib : Knows.{9} (Fusion.fiber) 19 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 (List Message)
  let s3 := extend s2 Nat
  have u0 := hasReadT.any s3
  have u1 := hasTUnit.any s3
  have u2 := app99 u0 u1
  have u3 := variableHere home ((List Message) → Message)
  have u4 := u3.pull (List Message)
  have u5 := u4.pull Nat
  have u6 := hasConsD.any s3
  have u7 := hasNumber.any s3
  have u8 := variableHere s2 Nat
  have u9 := app09 u7 u8
  have u10 := app99 u6 u9
  have u11 := variableHere s1 (List Message)
  have u12 := u11.pull Nat
  have u13 := app99 u10 u12
  have u14 := app99 u5 u13
  have u15 := app99 u2 u14
  have u16 := lam09 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  refine Has.same u18 ?_
  intro _
  funext a s n
  exact fieldAt a s n

theorem hasSeriesR : Knows.{9} (Fusion.series) 32 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasSpace.any s3
  have u1 := hasFamily.any s3
  have u2 := hasFib.any s3
  have u3 := variableHere home ((List Message) → Message)
  have u4 := u3.pull ((List Message) → Message)
  have u5 := u4.pull (List Message)
  have u6 := app99 u2 u5
  have u7 := variableHere s2 (List Message)
  have u8 := app99 u6 u7
  have u9 := app99 u1 u8
  have u10 := app99 u0 u9
  have u11 := lam99 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  exact u13

theorem hasTabulateR : Knows.{9} (Fusion.tabulate) 44 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasAssemble.any s3
  have u1 := hasFib.any s3
  have u2 := variableHere home ((List Message) → Message)
  have u3 := u2.pull ((List Message) → Message)
  have u4 := u3.pull (List Message)
  have u5 := app99 u1 u4
  have u6 := variableHere s2 (List Message)
  have u7 := app99 u5 u6
  have u8 := app99 u0 u7
  let s4 := extend s3 Nat
  have u9 := variableHere s1 ((List Message) → Message)
  have u10 := u9.pull (List Message)
  have u11 := u10.pull Nat
  have u12 := hasConsD.any s4
  have u13 := hasNumber.any s4
  have u14 := variableHere s3 Nat
  have u15 := app09 u13 u14
  have u16 := app99 u12 u15
  have u17 := u6.pull Nat
  have u18 := app99 u16 u17
  have u19 := app99 u11 u18
  have u20 := lam09 u19
  have u21 := app99 u8 u20
  have u22 := lam99 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  exact u24

theorem hasInspectR : Knows.{9} (Fusion.inspect) 48 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnpair.any s3
  let s4 := extend s3 Message
  let s5 := extend s4 Message
  have u1 := hasSection.any s5
  have u2 := hasFib.any s5
  have u3 := variableHere home ((List Message) → Message)
  have u4 := u3.pull ((List Message) → Message)
  have u5 := u4.pull (List Message)
  have u6 := u5.pull Message
  have u7 := u6.pull Message
  have u8 := app99 u2 u7
  have u9 := variableHere s2 (List Message)
  have u10 := u9.pull Message
  have u11 := u10.pull Message
  have u12 := app99 u8 u11
  have u13 := app99 u1 u12
  have u14 := variableHere s3 Message
  have u15 := u14.pull Message
  have u16 := app99 u13 u15
  have u17 := variableHere s4 Message
  have u18 := app99 u16 u17
  have u19 := lam99 u18
  have u20 := lam99 u19
  have u21 := app99 u0 u20
  have u22 := variableHere s1 ((List Message) → Message)
  have u23 := u22.pull (List Message)
  have u24 := app99 u23 u9
  have u25 := app99 u21 u24
  have u26 := lam99 u25
  have u27 := lam99 u26
  have u28 := lam99 u27
  refine Has.same u28 ?_
  intro _
  funext a b s
  dsimp only [Fusion.inspect]
  cases b s with
  | pair f i => exact view _ f i
  | _ => rfl

theorem hasAltR : Knows.{9} (Fusion.alternative) 22 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasSpace.any s4
  have u3 := hasEither.any s4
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
  intro _
  funext x y
  cases x <;> cases y <;> rfl

theorem hasLeftR : Knows.{9} (Fusion.leftIn) 40 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasApplyTm.any s5
  have u3 := variableHere s2 Index
  have u4 := u3.pull Message
  have u5 := u4.pull Index
  have u6 := app99 u2 u5
  have u7 := hasEither.any s5
  have u8 := app99 u7 u5
  have u9 := variableHere s4 Index
  have u10 := app99 u8 u9
  have u11 := app99 u6 u10
  have u12 := hasInl.any s5
  have u13 := app99 u12 u5
  have u14 := app99 u13 u9
  have u15 := app99 u11 u14
  have u16 := variableHere s3 Message
  have u17 := u16.pull Index
  have u18 := app99 u15 u17
  have u19 := lam99 u18
  have u20 := app99 u1 u19
  have u21 := variableHere s1 Message
  have u22 := u21.pull Index
  have u23 := u22.pull Message
  have u24 := app99 u20 u23
  have u25 := lam99 u24
  have u26 := lam99 u25
  have u27 := app99 u0 u26
  have u28 := variableHere home Message
  have u29 := u28.pull Message
  have u30 := app99 u27 u29
  have u31 := lam99 u30
  have u32 := lam99 u31
  refine Has.same u32 ?_
  intro _
  funext x y
  cases x <;> cases y <;> try rfl
  simp only [byValue,bySpace,evalAt,either,inl,opened]
  rfl

theorem hasRightR : Knows.{9} (Fusion.rightIn) 39 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnval.any s3
  let s4 := extend s3 Index
  let s5 := extend s4 Message
  have u2 := hasApplyTm.any s5
  have u3 := variableHere s3 Index
  have u4 := u3.pull Message
  have u5 := app99 u2 u4
  have u6 := hasEither.any s5
  have u7 := variableHere s2 Index
  have u8 := u7.pull Index
  have u9 := u8.pull Message
  have u10 := app99 u6 u9
  have u11 := app99 u10 u4
  have u12 := app99 u5 u11
  have u13 := hasInr.any s5
  have u14 := app99 u13 u9
  have u15 := app99 u14 u4
  have u16 := app99 u12 u15
  have u17 := variableHere s4 Message
  have u18 := app99 u16 u17
  have u19 := lam99 u18
  have u20 := lam99 u19
  have u21 := app99 u1 u20
  have u22 := variableHere s1 Message
  have u23 := u22.pull Index
  have u24 := app99 u21 u23
  have u25 := lam99 u24
  have u26 := app99 u0 u25
  have u27 := variableHere home Message
  have u28 := u27.pull Message
  have u29 := app99 u26 u28
  have u30 := lam99 u29
  have u31 := lam99 u30
  refine Has.same u31 ?_
  intro _
  funext x y
  cases x <;> cases y <;> try rfl
  simp only [byValue,bySpace,evalAt,either,inr,opened]
  rfl

theorem hasFour : Knows.{9} (Fusion.withFour) 81 := by
  let s1 := extend home (Index → Index → Index → Index → Message)
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnpair.any s4
  let s5 := extend s4 Message
  let s6 := extend s5 Message
  have u2 := hasUnpair.any s6
  let s7 := extend s6 Message
  let s8 := extend s7 Message
  have u3 := hasUnspace.any s8
  let s9 := extend s8 Index
  have u4 := hasUnspace.any s9
  let s10 := extend s9 Index
  have u5 := hasUnspace.any s10
  let s11 := extend s10 Index
  have u6 := hasUnspace.any s11
  have u7 := variableHere home (Index → Index → Index → Index → Message)
  have u8 := u7.pull Message
  have u9 := u8.pull Message
  have u10 := u9.pull Message
  have u11 := u10.pull Message
  have u12 := u11.pull Message
  have u13 := u12.pull Message
  have u14 := u13.pull Message
  have u15 := u14.pull Index
  have u16 := u15.pull Index
  have u17 := u16.pull Index
  have u18 := u17.pull Index
  have u19 := variableHere s8 Index
  have u20 := u19.pull Index
  have u21 := u20.pull Index
  have u22 := u21.pull Index
  have u23 := app99 u18 u22
  have u24 := variableHere s9 Index
  have u25 := u24.pull Index
  have u26 := u25.pull Index
  have u27 := app99 u23 u26
  have u28 := variableHere s10 Index
  have u29 := u28.pull Index
  have u30 := app99 u27 u29
  have u31 := variableHere s11 Index
  have u32 := app99 u30 u31
  have u33 := lam99 u32
  have u34 := app99 u6 u33
  have u35 := variableHere s7 Message
  have u36 := u35.pull Index
  have u37 := u36.pull Index
  have u38 := u37.pull Index
  have u39 := app99 u34 u38
  have u40 := lam99 u39
  have u41 := app99 u5 u40
  have u42 := variableHere s6 Message
  have u43 := u42.pull Message
  have u44 := u43.pull Index
  have u45 := u44.pull Index
  have u46 := app99 u41 u45
  have u47 := lam99 u46
  have u48 := app99 u4 u47
  have u49 := variableHere s5 Message
  have u50 := u49.pull Message
  have u51 := u50.pull Message
  have u52 := u51.pull Index
  have u53 := app99 u48 u52
  have u54 := lam99 u53
  have u55 := app99 u3 u54
  have u56 := variableHere s4 Message
  have u57 := u56.pull Message
  have u58 := u57.pull Message
  have u59 := u58.pull Message
  have u60 := app99 u55 u59
  have u61 := lam99 u60
  have u62 := lam99 u61
  have u63 := app99 u2 u62
  have u64 := variableHere s3 Message
  have u65 := u64.pull Message
  have u66 := u65.pull Message
  have u67 := app99 u63 u66
  have u68 := lam99 u67
  have u69 := lam99 u68
  have u70 := app99 u1 u69
  have u71 := variableHere s2 Message
  have u72 := u71.pull Message
  have u73 := app99 u70 u72
  have u74 := lam99 u73
  have u75 := lam99 u74
  have u76 := app99 u0 u75
  have u77 := variableHere s1 Message
  have u78 := app99 u76 u77
  have u79 := lam99 u78
  have u80 := lam99 u79
  refine Has.same u80 ?_
  intro _
  funext f x
  cases x with
  | pair p q =>
    cases p with
    | pair i j =>
      cases q with
      | pair k l =>
        cases i <;> try rfl
        cases j <;> try rfl
        cases k <;> cases l <;> rfl
      | _ => cases i <;> cases j <;> rfl
    | _ => rfl
  | _ => rfl

end
end Dovetail.Code
