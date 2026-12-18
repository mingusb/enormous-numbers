import FusionStack

/-! Assemble the simulation from uniform witnesses. The last declaration
produces the old value in a sample. Turning it into a constant growth
function costs one additional abstraction in FusionRepetition. -/

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem startsReady : Source starts 1200 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := rootBase.use s3
  have r6 := r5.ap r4 tree
  have r7 := tip.use s3
  have r8 := r6.test r7
  let s9 := push s3 Tower
  have r10 := here s3 Tower
  have r11 := slideReady.use s9
  have r12 := r4.under Tower
  have d13 := columnTier.fn columnTier
  have r14 := r11.ap r12 d13
  have r15 := r14.ap r10 columnTier
  have r16 := rootBase.use s9
  have r17 := r16.ap r15 tree
  have r18 := r16.ap r10 tree
  have r19 := r2.under Tower
  have r20 := r19.under Tower
  have r21 := r20.ap r18 tree
  have r22 := r17.test r21
  have r23 := columnTier.all r22
  let s24 := push s3 Nat
  have r25 := here s3 Nat
  let s26 := push s24 Tower
  have r27 := here s24 Tower
  let s28 := push s26 Tower
  have r29 := here s26 Tower
  have r30 := slideReady.use s28
  have r31 := r4.under Nat
  have r32 := r31.under Tower
  have r33 := r32.under Tower
  have r34 := r30.ap r33 d13
  have r35 := r27.under Tower
  have r36 := r34.ap r35 columnTier
  have r37 := r30.ap r36 d13
  have r38 := r37.ap r29 columnTier
  have r39 := successiveReady.use s28
  have r40 := r25.under Tower
  have r41 := r40.under Tower
  have d42 := Domain.num.fn columnTier
  have d43 := columnTier.fn d42
  have d44 := columnTier.fn d43
  have r45 := r39.ap r41 d44
  have r46 := r45.ap r35 d43
  have r47 := r46.ap r29 d42
  have r48 := spreadReady.use s28
  have r49 := r48.ap r47 columnTier
  have r50 := (levels.matching).use s28
  have d51 := columnTier.fn Domain.logic
  have d52 := columnTier.fn d51
  have r53 := r50.ap r41 d52
  have r54 := r53.ap r38 d51
  have r55 := r54.ap r49 Domain.logic
  have r56 := columnTier.all r55
  have r57 := columnTier.all r56
  have r58 := Domain.num.all r57
  have r59 := r23.both r58
  have r60 := r8.both r59
  have r61 := columnTier.lam Domain.logic r60
  have d62 := tree.fn tree
  have r63 := d62.lam d51 r61
  exact r63.weaken (n:=1200) (by decide)

theorem launchesReady : Source launches 1300 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := startsReady.use s3
  have r6 := r2.under Tower
  have d7 := columnTier.fn Domain.logic
  have r8 := r5.ap r6 d7
  have r9 := r8.ap r4 Domain.logic
  have r10 := columnTier.solve r9 (out:=fun i => launches i.2) (fun i => startsRule i.2)
  have d11 := tree.fn tree
  have r12 := d11.lam columnTier r10
  exact r12.weaken (n:=1300) (by decide)

theorem useReady : Source useSeries 1500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  have r5 := launchesReady.use s3
  have r6 := r2.under Tree
  have r7 := r5.ap r6 columnTier
  let s8 := push s3 Tower
  have r9 := here s3 Tower
  have r10 := seedReady.use s8
  have r11 := r4.under Tower
  have r12 := r10.ap r11 columnTier
  have r13 := slideReady.use s8
  have d14 := columnTier.fn columnTier
  have r15 := r13.ap r9 d14
  have r16 := r15.ap r12 columnTier
  have r17 := rootBase.use s8
  have r18 := r17.ap r16 tree
  have r19 := columnTier.lam tree r18
  have r20 := cascadeReady.use s3
  have d21 := columnTier.fn tree
  have d22 := Domain.num.fn d21
  have d23 := d21.fn d22
  have r24 := r20.ap r7 d23
  have r25 := r24.ap r19 d22
  have r26 := tree.lam d22 r25
  have d27 := tree.fn tree
  have d28 := tree.fn d22
  have r29 := d27.lam d28 r26
  exact r29.weaken (n:=1500) (by decide)

theorem crownReady : Source crown 1700 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := launchesReady.use s5
  have r8 := r2.under Tree
  have r9 := r8.under Nat
  have r10 := r7.ap r9 columnTier
  have r11 := useReady.use s5
  have d12 := columnTier.fn tree
  have d13 := Domain.num.fn d12
  have d14 := tree.fn d13
  have r15 := r11.ap r9 d14
  have r16 := r4.under Nat
  have r17 := r15.ap r16 d13
  have r18 := r17.ap r6 d12
  have r19 := r18.ap r10 tree
  have r20 := Domain.num.lam tree r19
  have r21 := fork.use s3
  have r22 := r21.ap r20 tree
  have r23 := tree.lam tree r22
  have d24 := tree.fn tree
  have r25 := d24.lam d24 r23
  refine Hit.weaken (Hit.eqn r25 ?_) (by decide)
  intro _;funext u x;exact congrArg Tree.fork (funext (seriesLevel u x))

theorem exploreReady : Source explore 1850 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → ((Tree → Tree) → (Tree → Tree)))
  have r2 := here s (Nat → ((Tree → Tree) → (Tree → Tree)))
  let s3 := push s1 (Tree → Tree)
  have r4 := here s1 (Tree → Tree)
  have r5 := crownReady.use s3
  have d6 := tree.fn tree
  have r7 := r5.ap r4 d6
  let s8 := push s3 Tree
  have r9 := here s3 Tree
  have r10 := r7.under Tree
  have r11 := r10.ap r9 tree
  have r13 := here s8 Nat
  have r14 := r2.under (Tree → Tree)
  have r15 := r14.under Tree
  have r16 := r15.under Nat
  have d17 := d6.fn d6
  have r18 := r16.ap r13 d17
  have r19 := r10.under Nat
  have r20 := r18.ap r19 d6
  have r21 := r9.under Nat
  have r22 := r20.ap r21 tree
  have r23 := Domain.num.lam tree r22
  have r24 := (leadReady tree).use s8
  have d25 := Domain.num.fn tree
  have d26 := d25.fn d25
  have r27 := r24.ap r11 d26
  have r28 := r27.ap r23 d25
  have r29 := fork.use s8
  have r30 := r29.ap r28 tree
  have r31 := tree.lam tree r30
  have r32 := r5.ap r31 d6
  have r33 := d6.lam d6 r32
  have d34 := Domain.num.fn d17
  have r35 := d34.lam d17 r33
  have r36 := crownReady.use s
  have r37 := (foldReady d17).use s
  have d38 := d34.fn d17
  have d39 := tree.fn d17
  have d40 := d38.fn d39
  have r41 := r37.ap r36 d40
  have r42 := r41.ap r35 d39
  exact r42.weaken (n:=1850) (by decide)

theorem excursionReady : Source excursion 2000 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  have r5 := reflectReady.use s3
  have r6 := r2.under Tree
  have d7 := tree.fn tree
  have r8 := r5.ap r6 d7
  have r9 := crownReady.use s3
  have r10 := r9.ap r8 d7
  have r11 := r10.ap r4 tree
  have r12 := exploreReady.use s3
  have d13 := d7.fn d7
  have r14 := r12.ap r11 d13
  have r15 := r14.ap r8 d7
  have r16 := r15.ap r11 tree
  have r17 := tree.lam tree r16
  have d18 := Domain.num.fn Domain.num
  have r19 := d18.lam d7 r17
  exact r19.weaken (n:=2000) (by decide)

theorem stageReady : Source stage 2200 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 Tree
  have r8 := here s5 Tree
  have r9 := excursionReady.use s7
  have r10 := r2.under Nat
  have r11 := r10.under Nat
  have r12 := r11.under Tree
  have d13 := tree.fn tree
  have r14 := r9.ap r12 d13
  have r15 := r14.ap r8 tree
  have r16 := tree.lam tree r15
  have r17 := Domain.num.lam d13 r16
  have r18 := tip.use s3
  have r19 := r4.iterate r18 r17 tree (fun i => stage i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r20 := Domain.num.lam tree r19
  have d21 := Domain.num.fn Domain.num
  have d22 := Domain.num.fn tree
  have r23 := d21.lam d22 r20
  exact r23.weaken (n:=2200) (by decide)

theorem coreReady : Source core 2400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have r3 := stageReady.use s1
  have d4 := Domain.num.fn tree
  have r5 := r3.ap r2 d4
  have r6 := fork.use s1
  have r7 := r6.ap r5 tree
  have r8 := excursionReady.use s1
  have d9 := tree.fn tree
  have r10 := r8.ap r2 d9
  have r11 := exploreReady.use s1
  have d12 := d9.fn d9
  have r13 := r11.ap r7 d12
  have r14 := r13.ap r10 d9
  have r15 := r14.ap r7 tree
  have d16 := Domain.num.fn Domain.num
  have r17 := d16.lam tree r15
  exact r17.weaken (n:=2400) (by decide)

theorem finishReady : Source finish 2600 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have r3 := reflectReady.use s1
  have d4 := tree.fn tree
  have r5 := r3.ap r2 d4
  have r6 := coreReady.use s1
  have r7 := r6.ap r2 tree
  have r8 := r5.ap r7 tree
  have r9 := runReady.use s1
  have d10 := Domain.num.fn Domain.num
  have d11 := tree.fn d10
  have r12 := r9.ap r2 d11
  have r13 := r12.ap r8 d10
  have r14 := d10.lam d10 r13
  exact r14.weaken (n:=2600) (by decide)

theorem investReady : Source invest 2800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have d3 := Domain.num.fn Domain.num
  let s4 := push s1 (Nat → (Nat → Nat))
  have r5 := here s1 (Nat → (Nat → Nat))
  let s6 := push s4 Nat
  have r7 := here s4 Nat
  have r8 := r5.under Nat
  have r9 := r8.ap r7 d3
  have r10 := finishReady.use s6
  have r11 := r10.ap r9 d3
  have r12 := Domain.num.lam d3 r11
  have r13 := visitReady.use s4
  have r14 := r13.ap r12 d3
  have d15 := Domain.num.fn d3
  have r16 := d15.lam d3 r14
  have r17 := (foldReady d3).use s1
  have d18 := d15.fn d3
  have d19 := tree.fn d3
  have d20 := d18.fn d19
  have r21 := r17.ap r2 d20
  have r22 := r21.ap r16 d19
  have r23 := d3.lam d19 r22
  exact r23.weaken (n:=2800) (by decide)

theorem reserveReady : Source reserve 3000 := by
  intro α β
  let s := openLab α β
  have r1 := fuelReady.use s
  have r2 := coreReady.use s
  have r3 := r2.ap r1 tree
  have r4 := investReady.use s
  have d5 := Domain.num.fn Domain.num
  have d6 := tree.fn d5
  have r7 := r4.ap r1 d6
  have r8 := r7.ap r3 d5
  exact r8.weaken (n:=3000) (by decide)

theorem valueReady : Source Canopy.value 3200 := by
  intro α β
  let s := openLab α β
  have r1 := reserveReady.use s
  have r2 := (Fusion.number 0).use s
  have r3 := r1.ap r2 Domain.num
  have r4 := finishReady.use s
  have d5 := Domain.num.fn Domain.num
  have r6 := r4.ap r1 d5
  have r7 := r6.ap r3 Domain.num
  exact r7.weaken (n:=3200) (by decide)


end
end Fusion.Bridge
