import FusionSimulation

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem repeater {A : Type} [Vessel A] {k} (da : Domain A k) : Source (@TreeColors.repeatOp A) (2*k+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s (A → A)
  have r2 := here s (A → A)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 A
  have r6 := here s3 A
  let s7 := push s5 Nat
  have r10 := here s7 A
  have r11 := r2.under Nat
  have r12 := r11.under A
  have r13 := r12.under Nat
  have r14 := r13.under A
  have r15 := r14.ap r10 da
  have r16 := da.lam da r15
  have d17 := da.fn da
  have r18 := Domain.num.lam d17 r16
  have r19 := r4.under A
  have r20 := r19.iterate r6 r18 da (fun i j => TreeColors.repeatOp i.1.1.2 j i.2) (fun _ => rfl) (fun _ _ => rfl)
  have r21 := da.lam da r20
  have r22 := Domain.num.lam d17 r21
  have d23 := Domain.num.fn d17
  have r24 := d17.lam d23 r22
  exact r24.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem tierReady : Source TreeColors.Altitude.tier 320 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 (Nat → Nat)
  have r8 := here s5 (Nat → Nat)
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  have r11 := (repeater Domain.num).use s9
  have r12 := r8.under Nat
  have d13 := Domain.num.fn Domain.num
  have d14 := Domain.num.fn d13
  have r15 := r11.ap r12 d14
  have r16 := r15.ap r10 d13
  have r17 := r16.ap r10 Domain.num
  have r18 := Domain.num.lam Domain.num r17
  have r19 := d13.lam d13 r18
  have d20 := d13.fn d13
  have r21 := Domain.num.lam d20 r19
  have r22 := r2.under Nat
  have r23 := r4.iterate r22 r21 d13 (fun i => TreeColors.Altitude.tier i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r24 := Domain.num.lam d13 r23
  have r25 := d13.lam d14 r24
  exact r25.weaken (n:=320) (by decide)

theorem arrowReady : Source TreeColors.arrows 350 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 (Nat → Nat)
  have r8 := here s5 (Nat → Nat)
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  have r11 := (Fusion.number 1).use s9
  have r12 := (repeater Domain.num).use s9
  have r13 := r8.under Nat
  have d14 := Domain.num.fn Domain.num
  have d15 := Domain.num.fn d14
  have r16 := r12.ap r13 d15
  have r17 := r16.ap r10 d14
  have r18 := r17.ap r11 Domain.num
  have r19 := Domain.num.lam Domain.num r18
  have r20 := d14.lam d14 r19
  have d21 := d14.fn d14
  have r22 := Domain.num.lam d21 r20
  have r23 := (supplied in5_2).use s3
  have r24 := r2.under Nat
  have r25 := r23.ap r24 d14
  have r26 := r4.iterate r25 r22 d14 (fun i => TreeColors.arrows i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r27 := Domain.num.lam d14 r26
  have r28 := Domain.num.lam d15 r27
  exact r28.weaken (n:=350) (by decide)

theorem knuthReady : Source Canopy.Witness.K 410 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := arrowReady.use s1
  have d4 := Domain.num.fn Domain.num
  have d5 := Domain.num.fn d4
  have r6 := r3.ap r2 d5
  have r7 := r6.ap r2 d4
  have r8 := r7.ap r2 Domain.num
  have r9 := Domain.num.lam Domain.num r8
  exact r9.weaken (n:=410) (by decide)

theorem decimalReady : Source (fun n : Nat => 10^n) 50 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (Fusion.number 10).use s1
  have r4 := (supplied in5_5).use s1
  have d5 := Domain.num.fn Domain.num
  have r6 := r4.ap r3 d5
  have r7 := r6.ap r2 Domain.num
  have r8 := Domain.num.lam Domain.num r7
  exact r8.weaken (n:=50) (by decide)

theorem constantValue : Source (fun _ : Nat => TreeColors.hundredFourthEntry) 3202 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r3 := valueReady.use s1
  have r4 := Domain.num.lam Domain.num r3
  exact r4.weaken (n:=3202) (by decide)


end
end Fusion.Bridge
