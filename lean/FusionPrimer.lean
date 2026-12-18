import FusionReceivers

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem trackReady : Source track 80 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Prop)
  have r2 := here s (Nat → Prop)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r6 := here s3 Nat
  have r7 := r6.advance
  have r8 := r4.under Nat
  have r9 := r8.test r7
  have r10 := r2.under Nat
  have r11 := r10.under Nat
  have r12 := r11.ap r6 Domain.logic
  have r13 := r9.both r12
  have r14 := Domain.num.lam Domain.logic r13
  have d15 := Domain.num.fn Domain.logic
  have r16 := Domain.num.lam d15 r14
  have d17 := Domain.num.fn d15
  have r18 := d15.lam d17 r16
  exact r18.weaken (n:=80) (by decide)

theorem ignitionReady : Source ignition 650 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Nat → Prop))
  have r2 := here s (List (Nat → Prop))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r7 := Hit.no s5
  have r8 := Domain.num.lam Domain.logic r7
  have d9 := Domain.num.fn Domain.logic
  have r10 := (d9.atD).use s3
  have r11 := r2.under Nat
  have d12 := d9.fn d9
  have d13 := Domain.num.fn d12
  have r14 := r10.ap r11 d13
  have r15 := r14.ap r4 d12
  have r16 := r15.ap r8 d9
  have r17 := trackReady.use s3
  have d18 := Domain.num.fn d9
  have r19 := r17.ap r16 d18
  have r20 := (Fusion.number 0).use s3
  have r21 := descentReady.use s3
  have d22 := Domain.num.fn tree
  have r23 := r21.ap r19 d22
  have r24 := r23.ap r20 tree
  have r25 := Domain.num.lam tree r24
  have r26 := fork.use s1
  have r27 := r26.ap r25 tree
  have d28 := d9.list
  have r29 := d28.lam tree r27
  exact r29.weaken (n:=650) (by decide)

theorem sparkReady : Source spark 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (Fusion.number 2).use s1
  have r4 := r2.advance
  have r5 := (supplied in5_5).use s1
  have d6 := Domain.num.fn Domain.num
  have r7 := r5.ap r3 d6
  have r8 := r7.ap r4 Domain.num
  have r9 := Domain.num.lam Domain.num r8
  exact r9.weaken (n:=60) (by decide)

theorem primeReady : Source prime 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Nat → Prop))
  have r2 := here s (List (Nat → Prop))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := sparkReady.use s3
  have r6 := ignitionReady.use s3
  have r7 := r2.under Nat
  have r8 := r6.ap r7 tree
  have d9 := Domain.num.fn Domain.logic
  have r10 := (d9.len).use s3
  have r11 := r10.ap r7 Domain.num
  have r12 := (supplied in5_0).use s3
  have d13 := Domain.num.fn Domain.num
  have r14 := r12.ap r11 d13
  have r15 := r14.ap r4 Domain.num
  have r16 := runReady.use s3
  have d17 := tree.fn d13
  have r18 := r16.ap r5 d17
  have r19 := r18.ap r8 d13
  have r20 := r19.ap r15 Domain.num
  have r21 := Domain.num.lam Domain.num r20
  have d22 := d9.list
  have r23 := d22.lam d13 r21
  exact r23.weaken (n:=800) (by decide)

theorem spectrumReady : Source spectrum 2000 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := instrumentsReady.use s1
  have d4 := site.fn Domain.logic
  have d5 := site.fn d4
  have d6 := d5.list
  have r7 := r3.ap r2 d6
  have r8 := durationReady.use s1
  have r9 := r8.ap r2 Domain.num
  have r10 := surveyReady.use s1
  have d11 := Domain.num.fn d6
  have r12 := r10.ap r7 d11
  have r13 := r12.ap r9 d6
  have r14 := stationReady.use s1
  have r15 := tapesReady.use s1
  have d16 := Domain.num.fn site
  have d17 := Domain.num.fn Domain.logic
  have d18 := d17.list
  have d19 := d16.fn d18
  have r20 := r15.ap r13 d19
  have r21 := r20.ap r14 d18
  have r22 := Domain.num.lam d18 r21
  exact r22.weaken (n:=2000) (by decide)

theorem fuelStep : Source (fun (_ w : Nat) => prime (spectrum w) w) 2100 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := spectrumReady.use s3
  have d6 := Domain.num.fn Domain.logic
  have d7 := d6.list
  have r8 := r5.ap r4 d7
  have r9 := primeReady.use s3
  have d10 := Domain.num.fn Domain.num
  have r11 := r9.ap r8 d10
  have r12 := r11.ap r4 Domain.num
  have r13 := Domain.num.lam Domain.num r12
  have r14 := Domain.num.lam d10 r13
  exact r14.weaken (n:=2100) (by decide)

theorem fuelReady : Source fuel 2200 := by
  have a := Domain.num.recursion (f:=fuel) (Fusion.number 1) fuelStep rfl (fun _ => rfl)
  exact a.weaken (n:=2200) (by decide)

end
end Fusion.Bridge
