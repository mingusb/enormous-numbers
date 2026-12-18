import FusionCrown

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem slideReady : Source slide 140 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  let s5 := push s3 Tower
  have r6 := here s3 Tower
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := towerAction.use s7
  have d10 := columnTier.fn Domain.logic
  have d11 := columnTier.fn d10
  have d12 := columnTier.fn d11
  have r13 := r9.ap r8 d12
  have r14 := r2.under Tower
  have r15 := r14.under Tower
  have r16 := r15.under Nat
  have r17 := r13.ap r16 d11
  have r18 := r4.under Tower
  have r19 := r18.under Nat
  have r20 := r17.ap r19 d10
  have r21 := r6.under Nat
  have r22 := r20.ap r21 Domain.logic
  have r23 := Domain.num.all r22
  have r24 := columnTier.solve r23 (out:=fun j => slide j.1.2 j.2) (fun j => slides j.1.2 j.2)
  have r25 := columnTier.lam columnTier r24
  have d26 := columnTier.fn columnTier
  have r27 := columnTier.lam d26 r25
  exact r27.weaken (n:=140) (by decide)

theorem seedReady : Source seeded 140 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tree
  have r2 := here s Tree
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := rootBase.use s3
  have r6 := r5.ap r4 tree
  have r7 := r2.under Tower
  have r8 := r6.test r7
  let s9 := push s3 Nat
  have r10 := here s3 Nat
  let s11 := push s9 Tower
  have r12 := here s9 Tower
  have r13 := towerAction.use s11
  have r14 := r10.under Tower
  have d15 := columnTier.fn Domain.logic
  have d16 := columnTier.fn d15
  have d17 := columnTier.fn d16
  have r18 := r13.ap r14 d17
  have r19 := r4.under Nat
  have r20 := r19.under Tower
  have r21 := r18.ap r20 d16
  have r22 := r21.ap r12 d15
  have r23 := r22.ap r12 Domain.logic
  have r24 := columnTier.all r23
  have r25 := Domain.num.all r24
  have r26 := r8.both r25
  have r27 := columnTier.solve r26 (out:=fun i => seeded i.2) (fun i => seededRule i.2)
  have r28 := tree.lam columnTier r27
  exact r28.weaken (n:=140) (by decide)

theorem spreadsReady : Source spreads 280 := by
  intro α β
  let s := openLab α β
  let s1 := push s ((Nat → Tower) → Tower)
  have r2 := here s ((Nat → Tower) → Tower)
  let s3 := push s1 (Nat → Tower)
  have r4 := here s1 (Nat → Tower)
  have r5 := r2.under (Nat → Tower)
  have r6 := r5.ap r4 columnTier
  have r7 := rootBase.use s3
  have r8 := r7.ap r6 tree
  let s9 := push s3 Nat
  have r10 := here s3 Nat
  have r11 := r4.under Nat
  have r12 := r11.ap r10 columnTier
  have r13 := rootBase.use s9
  have r14 := r13.ap r12 tree
  have r15 := Domain.num.lam tree r14
  have r16 := fork.use s3
  have r17 := r16.ap r15 tree
  have r18 := r8.test r17
  let s19 := push s3 Tower
  have r20 := here s3 Tower
  have r21 := r5.under Tower
  have r22 := r4.under Tower
  have r23 := r21.ap r22 columnTier
  have r24 := slideReady.use s19
  have d25 := columnTier.fn columnTier
  have r26 := r24.ap r23 d25
  have r27 := r26.ap r20 columnTier
  let s28 := push s19 Nat
  have r29 := here s19 Nat
  have r30 := r22.under Nat
  have r31 := r30.ap r29 columnTier
  have r32 := slideReady.use s28
  have r33 := r32.ap r31 d25
  have r34 := r20.under Nat
  have r35 := r33.ap r34 columnTier
  have r36 := Domain.num.lam columnTier r35
  have r37 := r21.ap r36 columnTier
  have r38 := r27.test r37
  have r39 := columnTier.all r38
  have r40 := r18.both r39
  have d41 := Domain.num.fn columnTier
  have r42 := d41.all r40
  have d43 := d41.fn columnTier
  have r44 := d43.lam Domain.logic r42
  exact r44.weaken (n:=280) (by decide)

theorem spreadReady : Source spread 300 := by
  have d := (Domain.num.fn columnTier).fn columnTier
  exact (d.cutoff spreadsReady spreadRule).weaken (n:=300) (by decide)

theorem cascadeReady : Source cascadeAt 360 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  let s3 := push s1 (Tower → Tree)
  have r4 := here s1 (Tower → Tree)
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  let s9 := push s7 (Tower → Tree)
  have r10 := here s7 (Tower → Tree)
  let s11 := push s9 Tower
  have r12 := here s9 Tower
  have r13 := slideReady.use s11
  have d14 := columnTier.fn columnTier
  have r15 := r13.ap r12 d14
  have r16 := r2.under (Tower → Tree)
  have r17 := r16.under Nat
  have r18 := r17.under Nat
  have r19 := r18.under (Tower → Tree)
  have r20 := r19.under Tower
  have r21 := r15.ap r20 columnTier
  have r22 := r10.under Tower
  have r23 := r22.ap r21 tree
  have r24 := columnTier.lam tree r23
  have d25 := columnTier.fn tree
  have r26 := d25.lam d25 r24
  have d27 := d25.fn d25
  have r28 := Domain.num.lam d27 r26
  have r29 := r4.under Nat
  have r30 := r6.iterate r29 r28 d25 (fun i => cascadeAt i.1.1.2 i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r31 := Domain.num.lam d25 r30
  have d32 := Domain.num.fn d25
  have r33 := d25.lam d32 r31
  have d34 := d25.fn d32
  have r35 := columnTier.lam d34 r33
  exact r35.weaken (n:=360) (by decide)

theorem downReady : Source down 450 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  have r3 := rootBase.use s1
  have r4 := cascadeReady.use s1
  have d5 := columnTier.fn tree
  have d6 := Domain.num.fn d5
  have d7 := d5.fn d6
  have r8 := r4.ap r2 d7
  have r9 := r8.ap r3 d6
  have r10 := columnTier.lam d6 r9
  refine Hit.weaken (Hit.eqn r10 ?_) (by decide)
  intro _;funext x;exact toBottom x

theorem voyageReady : Source voyage 470 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := slideReady.use s3
  have r6 := r2.under Tower
  have d7 := columnTier.fn columnTier
  have r8 := r5.ap r6 d7
  have r9 := r8.ap r4 columnTier
  let s10 := push s3 (Nat → Tower)
  have r11 := here s3 (Nat → Tower)
  have r12 := (leadReady columnTier).use s10
  have r13 := r4.under (Nat → Tower)
  have d14 := Domain.num.fn columnTier
  have d15 := d14.fn d14
  have r16 := r12.ap r13 d15
  have r17 := r16.ap r11 d14
  have r18 := spreadReady.use s10
  have r19 := r18.ap r17 columnTier
  have r20 := slideReady.use s10
  have r21 := r6.under (Nat → Tower)
  have r22 := r20.ap r21 d7
  have r23 := r22.ap r19 columnTier
  have r24 := d14.lam columnTier r23
  have r25 := (foldReady columnTier).use s3
  have d26 := d14.fn columnTier
  have d27 := tree.fn columnTier
  have d28 := d26.fn d27
  have r29 := r25.ap r9 d28
  have r30 := r29.ap r24 d27
  have r31 := columnTier.lam d27 r30
  have d32 := columnTier.fn d27
  have r33 := columnTier.lam d32 r31
  exact r33.weaken (n:=470) (by decide)

theorem successiveReady : Source successive 1100 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  let s5 := push s3 Tower
  have r6 := here s3 Tower
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  let s11 := push s9 Tower
  have r12 := here s9 Tower
  have r13 := tip.use s11
  have r14 := seedReady.use s11
  have r15 := r14.ap r13 columnTier
  have r16 := downReady.use s11
  have d17 := columnTier.fn tree
  have d18 := Domain.num.fn d17
  have r19 := r16.ap r15 d18
  have r20 := r2.under Tower
  have r21 := r20.under Tower
  have r22 := r21.under Nat
  have r23 := r22.under Nat
  have r24 := r23.under Tower
  have r25 := r19.ap r24 d17
  have r26 := r25.ap r12 tree
  have r27 := voyageReady.use s11
  have r28 := r4.under Tower
  have r29 := r28.under Nat
  have r30 := r29.under Nat
  have r31 := r30.under Tower
  have d32 := tree.fn columnTier
  have d33 := columnTier.fn d32
  have r34 := r27.ap r31 d33
  have r35 := r34.ap r12 d32
  have r36 := r35.ap r26 columnTier
  have r37 := columnTier.lam columnTier r36
  have d38 := columnTier.fn columnTier
  have r39 := Domain.num.lam d38 r37
  have r40 := slideReady.use s7
  have r41 := r40.ap r29 d38
  have r42 := r6.under Nat
  have r43 := r41.ap r42 columnTier
  have r44 := r8.iterate r43 r39 columnTier (fun i => successive i.1.1.1.2 i.1.1.2 i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r45 := Domain.num.lam columnTier r44
  have d46 := Domain.num.fn columnTier
  have r47 := columnTier.lam d46 r45
  have d48 := columnTier.fn d46
  have r49 := columnTier.lam d48 r47
  have d50 := columnTier.fn d48
  have r51 := Domain.num.lam d50 r49
  exact r51.weaken (n:=1100) (by decide)


end
end Fusion.Bridge
