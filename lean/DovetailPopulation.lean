import DovetailDynamics
import ColorCoagulation

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools pages width depth

def fromTable (d : Fusion.Medium) (k : Nat) (t : Nat → Fusion.Rate) :=
  Fusion.collect k fun i => Fusion.joint d (t i) (t (k-i))

theorem sameTable (d : Fusion.Medium) (j) :
    earlier Nat.succ (fromTable d) j = Fusion.population d j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => rw [Fusion.population,earlier]
    | succ k =>
      rw [Fusion.population,earlier]
      funext n
      rw [fromTable,Fusion.collect,Fusion.collect]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i e
      have h := Nat.le_of_lt_succ (List.mem_range.mp e)
      have l := Nat.sub_le k i
      simp only [dite_eq_left h,dite_eq_left l,ih i (Nat.lt_succ_of_le h),
        ih (k-i) (Nat.lt_succ_of_le l)]

theorem hasFromTable : Knows.{9} (fromTable) 250 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 Nat
  let s3 := extend s2 (Nat → Nat → Nat)
  have u0 := hasCollectR.any s3
  have u1 := variableHere s1 Nat
  have u2 := u1.pull (Nat → Nat → Nat)
  have u3 := app00 u0 u2
  let s4 := extend s3 Nat
  have u4 := hasJointR.any s4
  have u5 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u6 := u5.pull Nat
  have u7 := u6.pull (Nat → Nat → Nat)
  have u8 := u7.pull Nat
  have u9 := app90 u4 u8
  have u10 := variableHere s2 (Nat → Nat → Nat)
  have u11 := u10.pull Nat
  have u12 := variableHere s3 Nat
  have u13 := app00 u11 u12
  have u14 := app00 u9 u13
  have u15 := hasSub.any s4
  have u16 := u2.pull Nat
  have u17 := app00 u15 u16
  have u18 := app00 u17 u12
  have u19 := app00 u11 u18
  have u20 := app00 u14 u19
  have u21 := lam00 u20
  have u22 := app00 u3 u21
  have u23 := lam00 u22
  have u24 := lam00 u23
  have u25 := lam90 u24
  exact u25

theorem hasPopulation : Knows.{9} (Fusion.population) 257 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u0 := hasEarlierR.any s1
  have u1 := hasInc.any s1
  have u2 := app00 u0 u1
  have u3 := hasFromTable.any s1
  have u4 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u5 := app90 u3 u4
  have u6 := app00 u2 u5
  have u7 := lam90 u6
  refine Has.same u7 ?_
  intro _
  funext d j
  exact sameTable d j

theorem hasPatterns : Knows.{9} (Fusion.patterns) 14 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u0 := hasPow.any s1
  have u1 := hasTwo.any s1
  have u2 := app00 u0 u1
  have u3 := hasMul.any s1
  have u4 := hasLengthG.any s1
  have u5 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u6 := app90 u4 u5
  have u7 := app00 u3 u6
  have u8 := app00 u7 u6
  have u9 := app00 u2 u8
  have u10 := lam90 u9
  exact u10

theorem hasRunAt : Knows.{9} (Fusion.runAt) 266 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 Nat
  have u0 := hasPopulation.any s2
  have u1 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u2 := u1.pull Nat
  have u3 := app90 u0 u2
  have u4 := variableHere s1 Nat
  have u5 := app00 u3 u4
  have u6 := app00 u5 u4
  have u7 := lam00 u6
  have u8 := lam90 u7
  exact u8

theorem hasVolume : Knows.{9} (Fusion.volume) 555 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u0 := hasRunAt.any s1
  have u1 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u2 := app90 u0 u1
  have u3 := hasPatterns.any s1
  have u4 := app90 u3 u1
  have u5 := app00 u2 u4
  have u6 := app00 u2 u5
  have u7 := lam90 u6
  exact u7

theorem hasR105 : Knows.{0} (TreeColors.hundredFifthEntry) 6717 := by
  have u0 := hasVolume.any home
  have u1 := hasMedium.any home
  have u2 := app90 u0 u1
  exact u2

theorem hasMass : Knows.{0} (Fusion.population Fusion.medium) 6419 := by
  have u0 := hasPopulation.any home
  have u1 := hasMedium.any home
  have u2 := app90 u0 u1
  exact u2

end
end Dovetail.Code
