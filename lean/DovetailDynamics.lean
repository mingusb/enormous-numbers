import DovetailWiring

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

theorem hasPulseR : Knows.{9} (Fusion.pulse) 33 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 (List ((List Message) → Message))
  have u0 := hasAppendF.any s2
  have u1 := variableHere s1 (List ((List Message) → Message))
  have u2 := app99 u0 u1
  have u3 := hasEachF.any s2
  let s3 := extend s2 ((List Message) → Message)
  have u4 := hasEachF.any s3
  let s4 := extend s3 ((List Message) → Message)
  have u5 := hasMapGF.any s4
  have u6 := variableHere s4 (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)
  have u7 := variableHere s2 ((List Message) → Message)
  have u8 := u7.pull ((List Message) → Message)
  have u9 := u8.pull (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)
  have u10 := app99 u6 u9
  have u11 := variableHere s3 ((List Message) → Message)
  have u12 := u11.pull (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)
  have u13 := app99 u10 u12
  have u14 := lam99 u13
  have u15 := app99 u5 u14
  have u16 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u17 := u16.pull (List ((List Message) → Message))
  have u18 := u17.pull ((List Message) → Message)
  have u19 := u18.pull ((List Message) → Message)
  have u20 := app99 u15 u19
  have u21 := lam99 u20
  have u22 := app99 u4 u21
  have u23 := u1.pull ((List Message) → Message)
  have u24 := app99 u22 u23
  have u25 := lam99 u24
  have u26 := app99 u3 u25
  have u27 := app99 u26 u1
  have u28 := app99 u2 u27
  have u29 := lam99 u28
  have u30 := lam99 u29
  exact u30

theorem hasCloudR : Knows.{9} (Fusion.cloud) 111 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 (Nat → Nat)
  let s3 := extend s2 (Nat → Nat)
  have u0 := hasLoopPool.any s3
  have u1 := hasConsF.any s3
  have u2 := hasOneP.any s3
  have u3 := hasCountFn.any s3
  have u4 := variableHere s1 (Nat → Nat)
  have u5 := u4.pull (Nat → Nat)
  have u6 := app09 u3 u5
  have u7 := app99 u2 u6
  have u8 := app99 u1 u7
  have u9 := variableHere s2 (Nat → Nat)
  have u10 := app09 u3 u9
  have u11 := app99 u2 u10
  have u12 := app99 u1 u11
  have u13 := hasNilF.any s3
  have u14 := app99 u12 u13
  have u15 := app99 u8 u14
  have u16 := app99 u0 u15
  let s4 := extend s3 Nat
  let s5 := extend s4 (List ((List Message) → Message))
  have u17 := hasPulseR.any s5
  have u18 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u19 := u18.pull (Nat → Nat)
  have u20 := u19.pull (Nat → Nat)
  have u21 := u20.pull Nat
  have u22 := u21.pull (List ((List Message) → Message))
  have u23 := app99 u17 u22
  have u24 := variableHere s4 (List ((List Message) → Message))
  have u25 := app99 u23 u24
  have u26 := lam99 u25
  have u27 := lam09 u26
  have u28 := app99 u16 u27
  have u29 := lam09 u28
  have u30 := lam09 u29
  have u31 := lam99 u30
  refine Has.same u31 ?_
  intro _
  funext d u v n
  induction n with
  | zero => rfl
  | succ n ih => rw [Fusion.cloud,loop,ih]

theorem amountEq (a : Fusion.Particle) (i : Nat) :
    select (fun f : Nat → Nat => Fusion.fixed f = a []) (fun _ => 0) i = Fusion.amount a i := by
  by_cases p : ∃ f, Fusion.fixed f = a []
  · rw [Fusion.amount,select,dite_eq_left p,dite_eq_left p]
  · rw [Fusion.amount,select,dite_eq_right p,dite_eq_right p]

theorem hasAmountR : Knows.{9} (Fusion.amount) 40 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 Nat
  have u0 := hasChooseR.any s2
  let s3 := extend s2 (Nat → Nat)
  have u1 := hasEqD.any s3
  have u2 := hasCountFn.any s3
  have u3 := variableHere s2 (Nat → Nat)
  have u4 := app09 u2 u3
  have u5 := app99 u1 u4
  have u6 := variableHere home ((List Message) → Message)
  have u7 := u6.pull Nat
  have u8 := u7.pull (Nat → Nat)
  have u9 := hasNilD.any s3
  have u10 := app99 u8 u9
  have u11 := app90 u5 u10
  have u12 := lam00 u11
  have u13 := app00 u0 u12
  let s4 := extend s2 Nat
  have u14 := hasZero.any s4
  have u15 := lam00 u14
  have u16 := app00 u13 u15
  have u17 := variableHere s1 Nat
  have u18 := app00 u16 u17
  have u19 := lam00 u18
  have u20 := lam90 u19
  refine Has.same u20 ?_
  intro _
  funext a i
  exact amountEq a i

theorem hasYieldR : Knows.{9} (Fusion.yieldAt) 55 := by
  let s1 := extend home (List ((List Message) → Message))
  let s2 := extend s1 Nat
  have u0 := hasSum.any s2
  have u1 := hasMapFN.any s2
  let s3 := extend s2 ((List Message) → Message)
  have u2 := hasAmountR.any s3
  have u3 := variableHere s2 ((List Message) → Message)
  have u4 := app90 u2 u3
  have u5 := variableHere s1 Nat
  have u6 := u5.pull ((List Message) → Message)
  have u7 := app00 u4 u6
  have u8 := lam90 u7
  have u9 := app99 u1 u8
  have u10 := variableHere home (List ((List Message) → Message))
  have u11 := u10.pull Nat
  have u12 := app90 u9 u11
  have u13 := app00 u0 u12
  have u14 := lam00 u13
  have u15 := lam90 u14
  exact u15

theorem hasJointR : Knows.{9} (Fusion.joint) 197 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 (Nat → Nat)
  let s3 := extend s2 (Nat → Nat)
  let s4 := extend s3 Nat
  have u0 := hasPow.any s4
  have u1 := hasTwo.any s4
  have u2 := app00 u0 u1
  have u3 := hasAdd.any s4
  have u4 := hasInc.any s4
  have u5 := variableHere s3 Nat
  have u6 := app00 u4 u5
  have u7 := app00 u3 u6
  have u8 := hasYieldR.any s4
  have u9 := hasCloudR.any s4
  have u10 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u11 := u10.pull (Nat → Nat)
  have u12 := u11.pull (Nat → Nat)
  have u13 := u12.pull Nat
  have u14 := app99 u9 u13
  have u15 := variableHere s1 (Nat → Nat)
  have u16 := u15.pull (Nat → Nat)
  have u17 := u16.pull Nat
  have u18 := app09 u14 u17
  have u19 := variableHere s2 (Nat → Nat)
  have u20 := u19.pull Nat
  have u21 := app09 u18 u20
  have u22 := app09 u21 u5
  have u23 := app90 u8 u22
  have u24 := app00 u23 u5
  have u25 := app00 u7 u24
  have u26 := app00 u2 u25
  have u27 := lam00 u26
  have u28 := lam00 u27
  have u29 := lam00 u28
  have u30 := lam90 u29
  exact u30

theorem hasCollectR : Knows.{0} (Fusion.collect) 24 := by
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Nat → Nat)
  let s3 := extend s2 Nat
  have u0 := hasSum.any s3
  have u1 := hasMapNN.any s3
  have u2 := variableHere s1 (Nat → Nat → Nat)
  have u3 := u2.pull Nat
  have u4 := u3.pull Nat
  have u5 := variableHere s3 Nat
  have u6 := app00 u4 u5
  have u7 := variableHere s2 Nat
  have u8 := u7.pull Nat
  have u9 := app00 u6 u8
  have u10 := lam00 u9
  have u11 := app00 u1 u10
  have u12 := hasRange.any s3
  have u13 := hasInc.any s3
  have u14 := variableHere home Nat
  have u15 := u14.pull (Nat → Nat → Nat)
  have u16 := u15.pull Nat
  have u17 := app00 u13 u16
  have u18 := app00 u12 u17
  have u19 := app00 u11 u18
  have u20 := app00 u0 u19
  have u21 := lam00 u20
  have u22 := lam00 u21
  have u23 := lam00 u22
  exact u23

end
end Dovetail.Code
