import FusionCells

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem zeroLane : Source (populated 0) 140 := by
  intro α β
  let s := openLab α β
  let s1 := push s Wires
  have r2 := here s Wires
  have r3 := wireBase.use s1
  have r4 := r3.ap r2 Domain.num
  have r5 := (Fusion.number 0).use s1
  have r6 := r4.test r5
  let s7 := push s1 Nat
  have r8 := here s1 Nat
  let s9 := push s7 Wires
  have r10 := here s7 Wires
  have r11 := wireAction.use s9
  have r12 := r8.under Wires
  have d13 := columnLane.fn Domain.logic
  have d14 := columnLane.fn d13
  have d15 := columnLane.fn d14
  have r16 := r11.ap r12 d15
  have r17 := r2.under Nat
  have r18 := r17.under Wires
  have r19 := r16.ap r18 d14
  have r20 := r19.ap r10 d13
  have r21 := r20.ap r18 Domain.logic
  have r22 := columnLane.all r21
  have r23 := Domain.num.all r22
  have r24 := r6.both r23
  have r25 := columnLane.solve r24 (out:=fun _ => populated 0) (fun _ => zeros)
  exact r25.weaken (n:=140) (by decide)

theorem freshLane : Source populated 240 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Wires
  have r4 := here s1 Wires
  have r5 := wireBase.use s3
  have r6 := r5.ap r4 Domain.num
  have r7 := r2.under Wires
  have r8 := r6.test r7
  let s9 := push s3 Nat
  have r10 := here s3 Nat
  have r11 := r10.advance
  have r12 := zeroLane.use s9
  have r13 := (lanes.matching).use s9
  have d14 := columnLane.fn Domain.logic
  have d15 := columnLane.fn d14
  have r16 := r13.ap r11 d15
  have r17 := r4.under Nat
  have r18 := r16.ap r17 d14
  have r19 := r18.ap r12 Domain.logic
  have r20 := Domain.num.all r19
  have r21 := r8.both r20
  have r22 := columnLane.solve r21 (out:=fun k => populated k.2) (fun k => firstOnly k.2)
  have r23 := Domain.num.lam columnLane r22
  exact r23.weaken (n:=240) (by decide)

theorem implantReady : Source implant 200 := by
  intro α β
  let s := openLab α β
  let s1 := push s Frame
  have r2 := here s Frame
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Frame
  have r8 := here s5 Frame
  let s9 := push s7 Frame
  have r10 := here s7 Frame
  let s11 := push s9 Nat
  have r12 := here s9 Nat
  let s13 := push s11 Nat
  have r14 := here s11 Nat
  have r15 := r4.under Nat
  have r16 := r15.under Frame
  have r17 := r16.under Frame
  have r18 := r17.under Nat
  have r19 := r18.under Nat
  have r20 := r12.under Nat
  have r21 := r19.test r20
  have r22 := r6.under Frame
  have r23 := r22.under Frame
  have r24 := r23.under Nat
  have r25 := r24.under Nat
  have r26 := r14.test r25
  have r27 := r21.both r26
  have r28 := rows.use s13
  have r29 := r10.under Nat
  have r30 := r29.under Nat
  have d31 := Domain.num.fn columnLane
  have r32 := r28.ap r30 d31
  have r33 := r32.ap r14 columnLane
  have r34 := (Fusion.number 0).use s13
  have r35 := r8.under Frame
  have r36 := r35.under Nat
  have r37 := r36.under Nat
  have r38 := r28.ap r37 d31
  have r39 := r38.ap r34 columnLane
  have r40 := (lanes.matching).use s13
  have d41 := columnLane.fn Domain.logic
  have d42 := columnLane.fn d41
  have r43 := r40.ap r20 d42
  have r44 := r43.ap r33 d41
  have r45 := r44.ap r39 Domain.logic
  have r46 := r2.under Nat
  have r47 := r46.under Nat
  have r48 := r47.under Frame
  have r49 := r48.under Frame
  have r50 := r49.under Nat
  have r51 := r50.under Nat
  have r52 := r28.ap r51 d31
  have r53 := r52.ap r14 columnLane
  have r54 := r44.ap r53 Domain.logic
  have r55 := r27.choose r45 r54
  have r56 := Domain.num.all r55
  have r57 := Domain.num.all r56
  have r58 := frames.solve r57 (out:=fun v => implant v.1.1.1.2 v.1.1.2 v.1.2 v.2) (fun v => oneEdit v.1.1.1.2 v.1.1.2 v.1.2 v.2)
  have r59 := frames.lam frames r58
  have d60 := frames.fn frames
  have r61 := Domain.num.lam d60 r59
  have d62 := Domain.num.fn d60
  have r63 := Domain.num.lam d62 r61
  have d64 := Domain.num.fn d62
  have r65 := frames.lam d64 r63
  exact r65.weaken (n:=200) (by decide)

theorem encodeInitial : Source (fun p x y => row (initial p x y)) 340 := by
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
  have r9 := (Fusion.number 0).use s7
  have r10 := r8.test r9
  have r11 := (Fusion.number 1).use s7
  have r12 := r8.test r11
  have r13 := (Fusion.number 2).use s7
  have r14 := r8.test r13
  have r15 := r6.under Nat
  have r16 := r14.choose r15 r9
  have r17 := r4.under Nat
  have r18 := r17.under Nat
  have r19 := r12.choose r18 r16
  have r20 := r2.under Nat
  have r21 := r20.under Nat
  have r22 := r21.under Nat
  have r23 := r10.choose r22 r19
  have r24 := freshLane.use s7
  have r25 := r24.ap r23 columnLane
  have r26 := Domain.num.lam columnLane r25
  have d27 := Domain.num.fn columnLane
  have r28 := Domain.num.lam d27 r26
  have d29 := Domain.num.fn d27
  have r30 := Domain.num.lam d29 r28
  have d31 := Domain.num.fn d29
  have r32 := Domain.num.lam d31 r30
  refine Hit.weaken (Hit.eqn r32 ?_) (by decide)
  intro _;funext a b c i;apply columnEq.mpr;intro d
  cases d with
  | zero =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j+3 => rfl
  | succ d => rfl

theorem initialReady : Source initial 340 := encodeInitial.relabel rfl

end
end Fusion.Bridge
