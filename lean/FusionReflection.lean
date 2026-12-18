import FusionWiring

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem edgesReady : Source edges 1100 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Net
  have r4 := here s1 Net
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  have r11 := initialReady.use s9
  have r12 := r6.under Nat
  have r13 := r12.under Nat
  have d14 := Domain.num.fn frames
  have d15 := Domain.num.fn d14
  have r16 := r11.ap r13 d15
  have r17 := r16.ap r10 d14
  have r18 := r8.under Nat
  have r19 := r17.ap r18 frames
  have r20 := signalReady.use s9
  have r21 := r2.under Net
  have r22 := r21.under Nat
  have r23 := r22.under Nat
  have r24 := r23.under Nat
  have d25 := frames.fn Domain.logic
  have d26 := net.fn d25
  have r27 := r20.ap r24 d26
  have r28 := r4.under Nat
  have r29 := r28.under Nat
  have r30 := r29.under Nat
  have r31 := r27.ap r30 d25
  have r32 := r31.ap r19 Domain.logic
  have r33 := Domain.num.lam Domain.logic r32
  have d34 := Domain.num.fn Domain.logic
  have r35 := Domain.num.lam d34 r33
  have d36 := Domain.num.fn d34
  have r37 := Domain.num.lam d36 r35
  have d38 := Domain.num.fn d36
  have r39 := net.lam d38 r37
  have d40 := Domain.num.fn Domain.num
  have d41 := net.fn d38
  have r42 := d40.lam d41 r39
  exact r42.weaken (n:=1100) (by decide)

theorem forestReady : Source forest 1300 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := plugReady.use s5
  have r8 := r4.under Nat
  have r9 := r7.ap r8 net
  have r10 := edgesReady.use s5
  have r11 := r2.under Nat
  have r12 := r11.under Nat
  have d13 := Domain.num.fn Domain.logic
  have d14 := Domain.num.fn d13
  have d15 := Domain.num.fn d14
  have d16 := net.fn d15
  have r17 := r10.ap r12 d16
  have r18 := r17.ap r9 d15
  have r19 := r18.ap r6 d14
  have r20 := descentReady.use s5
  have d21 := Domain.num.fn tree
  have r22 := r20.ap r19 d21
  have r23 := fork.use s5
  have r24 := r23.ap r22 tree
  have r25 := Domain.num.lam tree r24
  have r26 := fork.use s3
  have r27 := r26.ap r25 tree
  have r28 := Domain.num.lam tree r27
  have d29 := Domain.num.fn Domain.num
  have r30 := d29.lam d21 r28
  exact r30.weaken (n:=1300) (by decide)

theorem reflectReady : Source reflect 1500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  have r5 := runReady.use s3
  have r6 := r2.under Tree
  have d7 := Domain.num.fn Domain.num
  have d8 := tree.fn d7
  have r9 := r5.ap r6 d8
  have r10 := r9.ap r4 d7
  have r11 := forestReady.use s3
  have d12 := Domain.num.fn tree
  have r13 := r11.ap r10 d12
  have r14 := (leadReady tree).use s3
  have d15 := d12.fn d12
  have r16 := r14.ap r4 d15
  have r17 := r16.ap r13 d12
  have r18 := fork.use s3
  have r19 := r18.ap r17 tree
  have r20 := tree.lam tree r19
  have d21 := tree.fn tree
  have r22 := d7.lam d21 r20
  exact r22.weaken (n:=1500) (by decide)


end
end Fusion.Bridge
