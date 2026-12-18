import ReturnRank

namespace Dovetail.Code
open Classical
noncomputable section

attribute [local irreducible] alphabet pools pages width depth

open TreeColors ReturnLaw

theorem hasEarlierNat : Knows.{0} (@earlier Nat) 1 :=
  atom.{0} (singleOp.{0} (fits Nat) (List.mem_of_getElem? (i:=11) rfl))

theorem hasOnesNat : Knows.{0} (ones) 27 := by
  have u0 := hasEarlierNat.any home
  have u1 := hasZero.any home
  have u2 := app00 u0 u1
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Nat)
  have u3 := hasAdd.any s2
  have u4 := variableHere s1 (Nat → Nat)
  have u5 := hasDiv.any s2
  have u6 := hasInc.any s2
  have u7 := variableHere home Nat
  have u8 := u7.pull (Nat → Nat)
  have u9 := app00 u6 u8
  have u10 := app00 u5 u9
  have u11 := hasTwo.any s2
  have u12 := app00 u10 u11
  have u13 := app00 u4 u12
  have u14 := app00 u3 u13
  have u15 := hasMod.any s2
  have u16 := app00 u15 u9
  have u17 := app00 u16 u11
  have u18 := app00 u14 u17
  have u19 := lam00 u18
  have u20 := lam00 u19
  have u21 := app00 u2 u20
  refine Has.same.{0,_} u21 ?_
  intro _
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [earlier,onesZero]
    | succ n =>
      rw [earlier,ones,ite_eq_right (by omega)]
      dsimp only
      have hv : n.succ.div 2 ≤ n := by change (n+1)/2 ≤ n; omega
      rw [dite_eq_left hv,ih _ (Nat.lt_succ_of_le hv)]
      rfl

theorem hasSinglePrice : Knows.{0} (fun n => price [n]) 42 := by
  let s1 := extend home Nat
  have u0 := hasPow.any s1
  have u1 := hasTwo.any s1
  have u2 := app00 u0 u1
  have u3 := hasSub.any s1
  have u4 := hasMul.any s1
  have u5 := app00 u4 u1
  have u6 := variableHere home Nat
  have u7 := app00 u5 u6
  have u8 := app00 u3 u7
  have u9 := hasOnesNat.any s1
  have u10 := app00 u9 u6
  have u11 := app00 u8 u10
  have u12 := app00 u2 u11
  have u13 := lam00 u12
  refine Has.same.{0,_} u13 ?_
  intro _
  funext n
  rw [optimum]
  rfl

theorem hasRecordRuler : Knows.{0} (Summit.rank107) 8337 := by
  let s1 := extend home Nat
  have u0 := hasSinglePrice.any s1
  have u1 := hasReach.any s1
  have u2 := hasPow.any s1
  have u3 := hasTwo.any s1
  have u4 := app00 u2 u3
  have u5 := hasAdd.any s1
  have u6 := variableHere home Nat
  have u7 := app00 u5 u6
  have u8 := hasCharged.any s1
  have u9 := app00 u8 u6
  have u10 := app00 u7 u9
  have u11 := app00 u4 u10
  have u12 := app00 u1 u11
  have u13 := app00 u0 u12
  have u14 := lam00 u13
  exact u14

theorem hasTide : Knows.{0} (ArrowRows.step (Summit.count Summit.rank107)) 8726 := by
  have u0 := hasStepR.any home
  have u1 := hasCount.any home
  have u2 := hasRecordRuler.any home
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  exact u4

end
end Dovetail.Code
