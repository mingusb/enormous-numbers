import FusionRouting

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem choiceReady : Source chosen 130 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := r2.advance
  have r5 := here s1 Nat
  have r6 := Domain.num.lam Domain.num r5
  have r7 := (leadReady Domain.num).use s1
  have d8 := Domain.num.fn Domain.num
  have d9 := d8.fn d8
  have r10 := r7.ap r3 d9
  have r11 := r10.ap r6 d8
  have r12 := Domain.num.lam d8 r11
  exact r12.weaken (by decide)

def branchAt (r : Edge) (g : Nat → Tree) (x : Nat) :=
  if Acc r x then
    Tree.fork fun i => if r (chosen x i) x then g (chosen x i) else .tip
  else Tree.tip

theorem expandDescend (r : Edge) (x : Nat) : descend r x = branchAt r (descend r) x := by
  by_cases h : Acc r x
  · rw [branchAt,ite_eq_left h,restored h]
  rw [branchAt,ite_eq_right h,descend,dite_eq_right h]

theorem descentUnique (r : Edge) (g : Nat → Tree) :
    (∀ x, g x = branchAt r g x) ↔ g = descend r := by
  constructor
  · intro e
    funext x
    by_cases h : Acc r x
    · induction h with
      | intro x a ih =>
        have b : Acc r x := Acc.intro x a
        rw [e,branchAt,ite_eq_left b,restored b]
        apply congrArg Tree.fork
        funext i
        by_cases c : r (chosen x i) x
        · rw [ite_eq_left c,ite_eq_left c,ih _ c]
        rw [ite_eq_right c,ite_eq_right c]
    rw [e,expandDescend,branchAt,branchAt,ite_eq_right h,ite_eq_right h]
  rintro rfl
  exact expandDescend r

theorem descentReady : Source descend 500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → (Nat → Prop))
  have r2 := here s (Nat → (Nat → Prop))
  let s3 := push s1 (Nat → Tree)
  have r4 := here s1 (Nat → Tree)
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := (accReady Domain.num).use s5
  have r8 := r2.under (Nat → Tree)
  have r9 := r8.under Nat
  have d10 := Domain.num.fn Domain.logic
  have r11 := r7.ap r9 d10
  have r12 := r11.ap r6 Domain.logic
  let s13 := push s5 Nat
  have r14 := here s5 Nat
  have r15 := choiceReady.use s13
  have r16 := r6.under Nat
  have d17 := Domain.num.fn Domain.num
  have r18 := r15.ap r16 d17
  have r19 := r18.ap r14 Domain.num
  have r20 := r9.under Nat
  have r21 := r20.ap r19 d10
  have r22 := r21.ap r16 Domain.logic
  have r23 := r4.under Nat
  have r24 := r23.under Nat
  have r25 := r24.ap r19 tree
  have r26 := tip.use s13
  have r27 := r22.choose r25 r26
  have r28 := Domain.num.lam tree r27
  have r29 := fork.use s5
  have r30 := r29.ap r28 tree
  have r31 := r23.ap r6 tree
  have r32 := tip.use s5
  have r33 := r12.choose r30 r32
  have r34 := r31.test r33
  have r35 := Domain.num.all r34
  have d36 := Domain.num.fn tree
  have r37 := d36.solve r35 (out:=fun k => descend k.2) (fun k => descentUnique k.2)
  have d38 := Domain.num.fn d10
  have r39 := d38.lam d36 r37
  exact r39.weaken (by decide)


end
end Fusion.Bridge
