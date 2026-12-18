import DovetailFamilies

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

open Fusion.Dot

theorem loopEq (s : Nat → Message → Message) (d : Message) (n) :
    loop d s n = Fusion.repeatAt s d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,Fusion.repeatAt,ih]

theorem hasCycleR : Knows.{9} (Fusion.cycle) 53 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnpair.any s3
  let s4 := extend s3 Message
  let s5 := extend s4 Message
  have u1 := hasReadN.any s5
  have u2 := variableHere s4 Message
  have u3 := app99 u1 u2
  let s6 := extend s5 Nat
  have u4 := hasLoopD.any s6
  have u5 := variableHere s3 Message
  have u6 := u5.pull Message
  have u7 := u6.pull Nat
  have u8 := app99 u4 u7
  let s7 := extend s6 Nat
  let s8 := extend s7 Message
  have u9 := variableHere s1 ((List Message) → Message)
  have u10 := u9.pull (List Message)
  have u11 := u10.pull Message
  have u12 := u11.pull Message
  have u13 := u12.pull Nat
  have u14 := u13.pull Nat
  have u15 := u14.pull Message
  have u16 := hasConsD.any s8
  have u17 := variableHere s7 Message
  have u18 := app99 u16 u17
  have u19 := hasNumber.any s8
  have u20 := variableHere s6 Nat
  have u21 := u20.pull Message
  have u22 := app09 u19 u21
  have u23 := app99 u16 u22
  have u24 := variableHere s2 (List Message)
  have u25 := u24.pull Message
  have u26 := u25.pull Message
  have u27 := u26.pull Nat
  have u28 := u27.pull Nat
  have u29 := u28.pull Message
  have u30 := app99 u23 u29
  have u31 := app99 u18 u30
  have u32 := app99 u15 u31
  have u33 := lam99 u32
  have u34 := lam09 u33
  have u35 := app99 u8 u34
  have u36 := variableHere s5 Nat
  have u37 := app09 u35 u36
  have u38 := lam09 u37
  have u39 := app99 u3 u38
  have u40 := lam99 u39
  have u41 := lam99 u40
  have u42 := app99 u0 u41
  have u43 := variableHere home ((List Message) → Message)
  have u44 := u43.pull ((List Message) → Message)
  have u45 := u44.pull (List Message)
  have u46 := app99 u45 u24
  have u47 := app99 u42 u46
  have u48 := lam99 u47
  have u49 := lam99 u48
  have u50 := lam99 u49
  refine Has.same u50 ?_
  intro _
  funext a b s
  dsimp only [Fusion.cycle]
  cases a s with
  | pair d i =>
    simp only [byPair,countCase,sameRead,loopEq]
    rfl
  | _ => rfl

end
end Dovetail.Code
