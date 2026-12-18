import FusionTraversal

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem packReady : Source pack 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := (supplied in5_0).use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have r8 := r5.ap r6 d7
  have r9 := r8.ap r4 Domain.num
  have r10 := (supplied in5_2).use s3
  have r11 := r10.ap r9 d7
  have r12 := r11.ap r9 Domain.num
  have r13 := r5.ap r12 d7
  have r14 := r13.ap r6 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  have r16 := Domain.num.lam d7 r15
  exact r16.weaken (by decide)

theorem leadReady {A : Type} [Vessel A] {k} (da : Domain A k) : Source (@ahead A) (k+60) := by
  intro α β
  let s := openLab α β
  let s1 := push s A
  have r2 := here s A
  let s3 := push s1 (Nat → A)
  have r4 := here s1 (Nat → A)
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := (Fusion.number 0).use s5
  have r8 := r6.test r7
  have r9 := (Fusion.number 1).use s5
  have r10 := (supplied in5_1).use s5
  have d11 := Domain.num.fn Domain.num
  have r12 := r10.ap r6 d11
  have r13 := r12.ap r9 Domain.num
  have r14 := r4.under Nat
  have r15 := r14.ap r13 da
  have r16 := r2.under (Nat → A)
  have r17 := r16.under Nat
  have r18 := r8.choose r17 r15
  have r19 := Domain.num.lam da r18
  have d20 := Domain.num.fn da
  have r21 := d20.lam d20 r19
  have d22 := d20.fn d20
  have r23 := da.lam d22 r21
  refine Hit.weaken (Hit.eqn r23 ?_) (by simp only [maxPlus,Nat.max_le];omega)
  intro j;funext x g i;cases i with
  | zero => exact ite_eq_left rfl
  | succ j => exact ite_eq_right (Nat.succ_ne_zero j)

theorem equalReady : Source Net.equal 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := r4.under Nat
  have r8 := r7.pair r6
  have r9 := r2.under Nat
  have r10 := r9.under Nat
  have r11 := r10.pair r8
  have d12 := Domain.num.prod Domain.num
  have d13 := Domain.num.prod d12
  have d14 := Domain.num.prod d13
  have d15 := d13.sum d12
  have d16 := d13.sum d15
  have d17 := d12.sum d16
  have d18 := d14.sum d17
  have r19 := r11.inl d18
  have r20 := simpleReady.use s5
  have r21 := r20.ap r19 net
  have r22 := Domain.num.lam net r21
  have d23 := Domain.num.fn net
  have r24 := Domain.num.lam d23 r22
  have d25 := Domain.num.fn d23
  have r26 := Domain.num.lam d25 r24
  exact r26.weaken (by decide)

theorem applyReady : Source Net.apply 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := r6.under Nat
  have r10 := r9.pair r8
  have r11 := r4.under Nat
  have r12 := r11.under Nat
  have r13 := r12.pair r10
  have r14 := r2.under Nat
  have r15 := r14.under Nat
  have r16 := r15.under Nat
  have r17 := r16.pair r13
  have d18 := Domain.num.prod Domain.num
  have d19 := Domain.num.prod d18
  have d20 := d19.sum d18
  have d21 := d19.sum d20
  have d22 := d18.sum d21
  have r23 := r17.inl d22
  have r24 := r23.inr d19
  have r25 := simpleReady.use s7
  have r26 := r25.ap r24 net
  have r27 := Domain.num.lam net r26
  have d28 := Domain.num.fn net
  have r29 := Domain.num.lam d28 r27
  have d30 := Domain.num.fn d28
  have r31 := Domain.num.lam d30 r29
  have d32 := Domain.num.fn d30
  have r33 := Domain.num.lam d32 r31
  exact r33.weaken (by decide)

theorem afterReady : Source Net.after 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := r2.under Nat
  have r6 := r5.pair r4
  have d7 := Domain.num.prod Domain.num
  have d8 := Domain.num.prod d7
  have d9 := d8.sum d7
  have d10 := d8.sum d9
  have r11 := r6.inl d10
  have d12 := Domain.num.prod d8
  have r13 := r11.inr d12
  have r14 := r13.inr d8
  have r15 := simpleReady.use s3
  have r16 := r15.ap r14 net
  have r17 := Domain.num.lam net r16
  have d18 := Domain.num.fn net
  have r19 := Domain.num.lam d18 r17
  exact r19.weaken (by decide)

theorem sumReady : Source Net.sum 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := r4.under Nat
  have r8 := r7.pair r6
  have r9 := r2.under Nat
  have r10 := r9.under Nat
  have r11 := r10.pair r8
  have d12 := Domain.num.prod Domain.num
  have d13 := Domain.num.prod d12
  have d14 := d13.sum d12
  have r15 := r11.inl d14
  have r16 := r15.inr d12
  have d17 := Domain.num.prod d13
  have r18 := r16.inr d17
  have r19 := r18.inr d13
  have r20 := simpleReady.use s5
  have r21 := r20.ap r19 net
  have r22 := Domain.num.lam net r21
  have d23 := Domain.num.fn net
  have r24 := Domain.num.lam d23 r22
  have d25 := Domain.num.fn d23
  have r26 := Domain.num.lam d25 r24
  exact r26.weaken (by decide)

theorem productReady : Source Net.product 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := r4.under Nat
  have r8 := r7.pair r6
  have r9 := r2.under Nat
  have r10 := r9.under Nat
  have r11 := r10.pair r8
  have d12 := Domain.num.prod Domain.num
  have r13 := r11.inl d12
  have d14 := Domain.num.prod d12
  have r15 := r13.inr d14
  have r16 := r15.inr d12
  have d17 := Domain.num.prod d14
  have r18 := r16.inr d17
  have r19 := r18.inr d14
  have r20 := simpleReady.use s5
  have r21 := r20.ap r19 net
  have r22 := Domain.num.lam net r21
  have d23 := Domain.num.fn net
  have r24 := Domain.num.lam d23 r22
  have d25 := Domain.num.fn d23
  have r26 := Domain.num.lam d25 r24
  exact r26.weaken (by decide)

theorem probeReady : Source Net.probe 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := r2.under Nat
  have r6 := r5.pair r4
  have d7 := Domain.num.prod Domain.num
  have d8 := Domain.num.prod d7
  have r9 := r6.inr d8
  have r10 := r9.inr d8
  have r11 := r10.inr d7
  have d12 := Domain.num.prod d8
  have r13 := r11.inr d12
  have r14 := r13.inr d8
  have r15 := simpleReady.use s3
  have r16 := r15.ap r14 net
  have r17 := Domain.num.lam net r16
  have d18 := Domain.num.fn net
  have r19 := Domain.num.lam d18 r17
  exact r19.weaken (by decide)

theorem hideReady : Source Net.hide 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Net
  have r6 := here s3 Net
  have r7 := r2.under Nat
  have r8 := r7.under Net
  have r9 := r4.under Net
  have r10 := r8.pair r9
  have d11 := Domain.num.prod Domain.num
  have d12 := Domain.num.prod d11
  have d13 := Domain.num.prod d12
  have r14 := r10.inl d13
  have r15 := wrapReady.use s5
  have d16 := net.fn net
  have r17 := r15.ap r14 d16
  have r18 := r17.ap r6 net
  have r19 := net.lam net r18
  have r20 := Domain.num.lam d16 r19
  have d21 := Domain.num.fn d16
  have r22 := Domain.num.lam d21 r20
  exact r22.weaken (by decide)

theorem accessReady : Source Net.access 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Net
  have r10 := here s7 Net
  have r11 := r6.under Nat
  have r12 := r11.under Net
  have r13 := r8.under Net
  have r14 := r12.pair r13
  have r15 := r4.under Nat
  have r16 := r15.under Nat
  have r17 := r16.under Net
  have r18 := r17.pair r14
  have r19 := r2.under Nat
  have r20 := r19.under Nat
  have r21 := r20.under Nat
  have r22 := r21.under Net
  have r23 := r22.pair r18
  have d24 := Domain.num.prod Domain.num
  have r25 := r23.inr d24
  have r26 := wrapReady.use s9
  have d27 := net.fn net
  have r28 := r26.ap r25 d27
  have r29 := r28.ap r10 net
  have r30 := net.lam net r29
  have r31 := Domain.num.lam d27 r30
  have d32 := Domain.num.fn d27
  have r33 := Domain.num.lam d32 r31
  have d34 := Domain.num.fn d32
  have r35 := Domain.num.lam d34 r33
  have d36 := Domain.num.fn d34
  have r37 := Domain.num.lam d36 r35
  exact r37.weaken (by decide)


end
end Fusion.Bridge
