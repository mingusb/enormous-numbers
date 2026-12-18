import FusionWalk

/-! A universal property suffices for recursion. A candidate fold is a
function on all trees. Its two equations force the value at each tree
by induction. The singleton reaction then produces the required fold. -/

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem maxPlus (a b c : Nat) : max a b + c = max (a+c) (b+c) := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.add_le_add_right h c)]
  rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.add_le_add_right h c)]

def fold {A : Type} (z : A) (g : (Nat → A) → A) : Tree → A :=
  Tree.rec (motive := fun _ => A) z (fun _ r => g r)

theorem foldUnique {A : Type} (z : A) (g : (Nat → A) → A) (r : Tree → A) :
    (r .tip = z ∧ ∀ f, r (.fork f) = g fun i => r (f i)) ↔ r = fold z g := by
  constructor
  · rintro ⟨h,a⟩
    funext t
    induction t with
    | tip => exact h
    | fork f ih => exact (a f).trans (congrArg g (funext ih))
  rintro rfl
  exact ⟨rfl,fun _ => rfl⟩

theorem accRule {A : Type _} (r : A → A → Prop) (x : A) :
    (∀ q : A → Prop, (∀ z, (∀ y, r y z → q y) → q z) → q x) ↔ Acc r x := by
  constructor
  · exact fun h => h (Acc r) Acc.intro
  intro h q a
  induction h with | intro z _ ih => exact a z ih

theorem foldReady {A : Type} [Vessel A] {k} (da : Domain A k) : Source (@fold A) (k+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s A
  have r2 := here s A
  let s3 := push s1 ((Nat → A) → A)
  have r4 := here s1 ((Nat → A) → A)
  let s5 := push s3 (Tree → A)
  have r6 := here s3 (Tree → A)
  have r7 := tip.use s5
  have r8 := r6.ap r7 da
  have r9 := r2.under ((Nat → A) → A)
  have r10 := r9.under (Tree → A)
  have r11 := r8.test r10
  let s12 := push s5 (Nat → Tree)
  have r13 := here s5 (Nat → Tree)
  have r14 := fork.use s12
  have r15 := r14.ap r13 tree
  have r16 := r6.under (Nat → Tree)
  have r17 := r16.ap r15 da
  have r19 := here s12 Nat
  have r20 := r13.under Nat
  have r21 := r20.ap r19 tree
  have r22 := r16.under Nat
  have r23 := r22.ap r21 da
  have r24 := Domain.num.lam da r23
  have r25 := r4.under (Tree → A)
  have r26 := r25.under (Nat → Tree)
  have r27 := r26.ap r24 da
  have r28 := r17.test r27
  have d29 := Domain.num.fn tree
  have r30 := d29.all r28
  have r31 := r11.both r30
  have d32 := tree.fn da
  have r33 := d32.solve r31 (out:=fun i => fold i.1.2 i.2) (fun i => foldUnique i.1.2 i.2)
  have d34 := Domain.num.fn da
  have d35 := d34.fn da
  have r36 := d35.lam d32 r33
  have d37 := d35.fn d32
  have r38 := da.lam d37 r36
  exact r38.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem runReady : Source run 250 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have r3 := visitReady.use s1
  have r4 := (foldReady (Domain.num.fn Domain.num)).use s1
  have d5 := Domain.num.fn Domain.num
  have d6 := Domain.num.fn d5
  have d7 := d6.fn d5
  have d8 := tree.fn d5
  have d9 := d7.fn d8
  have r10 := r4.ap r2 d9
  have r11 := r10.ap r3 d8
  have r12 := d5.lam d8 r11
  exact r12.weaken (by decide)

theorem accReady {A : Type _} [Vessel A] {k} (da : Domain A k) : Source (@Acc A) (k+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s (A → (A → Prop))
  have r2 := here s (A → (A → Prop))
  let s3 := push s1 A
  have r4 := here s1 A
  let s5 := push s3 (A → Prop)
  have r6 := here s3 (A → Prop)
  let s7 := push s5 A
  have r8 := here s5 A
  have r10 := here s7 A
  have r11 := r2.under A
  have r12 := r11.under (A → Prop)
  have r13 := r12.under A
  have r14 := r13.under A
  have d15 := da.fn Domain.logic
  have r16 := r14.ap r10 d15
  have r17 := r8.under A
  have r18 := r16.ap r17 Domain.logic
  have r19 := r6.under A
  have r20 := r19.under A
  have r21 := r20.ap r10 Domain.logic
  have r22 := r18.imp r21
  have r23 := da.all r22
  have r24 := r19.ap r8 Domain.logic
  have r25 := r23.imp r24
  have r26 := da.all r25
  have r27 := r4.under (A → Prop)
  have r28 := r6.ap r27 Domain.logic
  have r29 := r26.imp r28
  have r30 := d15.all r29
  have r31 := da.lam Domain.logic r30
  have d32 := da.fn d15
  have r33 := d32.lam d15 r31
  refine Hit.weaken (Hit.eqn r33 ?_) (by simp only [maxPlus,Nat.max_le];omega)
  intro i;funext r x; exact propext (accRule r x)


end
end Fusion.Bridge
