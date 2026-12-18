import FusionCalibration

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open TreeColors

theorem boardReady : Source board 1900 := by
  intro α β
  let s := openLab α β
  have r1 := (Fusion.number 32).use s
  have r2 := instrumentsReady.use s
  have d3 := site.fn Domain.logic
  have d4 := site.fn d3
  have d5 := d4.list
  have r6 := r2.ap r1 d5
  have r7 := durationReady.use s
  have r8 := r7.ap r1 Domain.num
  have r9 := surveyReady.use s
  have d10 := Domain.num.fn d5
  have r11 := r9.ap r6 d10
  have r12 := r11.ap r8 d5
  exact r12.weaken (n:=1900) (by decide)

theorem tracesReady : Source traces 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r6 := here s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := stationReady.use s7
  have r10 := r9.ap r8 site
  have r11 := r4.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r12 := r11.under Nat
  have r13 := r9.ap r12 site
  have r14 := readoutReady.use s7
  have r15 := r2.under Nat
  have r16 := r15.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r17 := r16.under Nat
  have d18 := site.fn Domain.logic
  have d19 := site.fn d18
  have d20 := d19.list
  have d21 := d20.prod d20
  have d22 := site.fn d21
  have d23 := site.fn d22
  have r24 := r14.ap r17 d23
  have r25 := r24.ap r10 d22
  have r26 := r25.ap r13 d21
  have r27 := (d21.mem).use s7
  have d28 := d21.list
  have d29 := d28.fn Domain.logic
  have r30 := r27.ap r26 d29
  have r31 := r6.under Nat
  have r32 := r30.ap r31 Domain.logic
  have r33 := Domain.num.lam Domain.logic r32
  have d34 := Domain.num.fn Domain.logic
  have r35 := d28.lam d34 r33
  have r36 := cardsReady.use s3
  have r37 := r36.ap r15 d28
  have r38 := (selectionsReady d21).use s3
  have d39 := d28.list
  have r40 := r38.ap r37 d39
  have r41 := (d28.map d34).use s3
  have d42 := d34.list
  have d43 := d39.fn d42
  have r44 := r41.ap r35 d43
  have r45 := r44.ap r40 d42
  have r46 := Domain.num.lam d42 r45
  have d47 := Domain.num.fn d42
  have r48 := d20.lam d47 r46
  exact r48.weaken (n:=800) (by decide)

theorem indexReady : Source index 2300 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := boardReady.use s1
  have r4 := tracesReady.use s1
  have d5 := Domain.num.fn Domain.logic
  have d6 := d5.list
  have d7 := Domain.num.fn d6
  have r8 := r4.ap r3 d7
  have r9 := r8.ap r2 d6
  have r10 := (Fusion.number 0).use s1
  have r11 := primeReady.use s1
  have d12 := Domain.num.fn Domain.num
  have r13 := r11.ap r9 d12
  have r14 := r13.ap r10 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  exact r15.weaken (n:=2300) (by decide)

theorem unitReady : Source PlotScale.unit 470 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (Fusion.number 2).use s1
  have r4 := (supplied in5_1).use s1
  have d5 := Domain.num.fn Domain.num
  have r6 := r4.ap r2 d5
  have r7 := r6.ap r3 Domain.num
  have r8 := arrowReady.use s1
  have d9 := Domain.num.fn d5
  have r10 := r8.ap r2 d9
  have r11 := r10.ap r7 d5
  have r12 := r11.ap r2 Domain.num
  have r13 := Domain.num.lam Domain.num r12
  exact r13.weaken (n:=470) (by decide)

theorem altitudeBase : Source ArrowRows.Y 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := unitReady.use s3
  have r6 := (repeater Domain.num).use s3
  have d7 := Domain.num.fn Domain.num
  have d8 := Domain.num.fn d7
  have r9 := r6.ap r5 d8
  have r10 := r9.ap r4 d7
  have r11 := r10.ap r4 Domain.num
  have r12 := Domain.num.lam Domain.num r11
  have r13 := r5.ap r4 Domain.num
  have r14 := r9.ap r13 d7
  have r15 := r14.ap r4 Domain.num
  have r16 := Domain.num.lam Domain.num r15
  have r17 := r2.advance
  have r18 := (repeater Domain.num).use s1
  have r19 := r18.ap r16 d8
  have r20 := r19.ap r17 d7
  have r21 := r20.ap r2 Domain.num
  have r22 := r18.ap r12 d8
  have r23 := r22.ap r2 d7
  have r24 := r23.ap r21 Domain.num
  have r25 := Domain.num.lam Domain.num r24
  exact r25.weaken (n:=800) (by decide)

theorem altitudeReady : Source Altitude.scale 1500 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  let s5 := push s3 (Nat → Nat)
  have r6 := here s3 (Nat → Nat)
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := (Fusion.number 8).use s7
  have r10 := (supplied in5_3).use s7
  have d11 := Domain.num.fn Domain.num
  have r12 := r10.ap r8 d11
  have r13 := r12.ap r9 Domain.num
  have r14 := tierReady.use s7
  have r15 := r6.under Nat
  have d16 := Domain.num.fn d11
  have r17 := r14.ap r15 d16
  have r18 := r17.ap r13 d11
  have r19 := r18.ap r8 Domain.num
  have r20 := Domain.num.lam Domain.num r19
  have r21 := d11.lam d11 r20
  have d22 := d11.fn d11
  have r23 := Domain.num.lam d22 r21
  have r24 := altitudeBase.use s1
  have r25 := r2.iterate r24 r23 d11 (fun _ => Altitude.scale) (fun _ => rfl) (fun _ _ => rfl)
  have r26 := Domain.num.lam d11 r25
  exact r26.weaken (n:=1500) (by decide)

theorem chargeReady : Source (ArrowRows.step (Summit.count index)) 2700 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := unitReady.use s1
  have r4 := indexReady.use s1
  have r5 := r4.ap r2 Domain.num
  have r6 := altitudeReady.use s1
  have d7 := Domain.num.fn Domain.num
  have r8 := r6.ap r5 d7
  have r9 := r8.ap r2 Domain.num
  have r10 := (repeater Domain.num).use s1
  have d11 := Domain.num.fn d7
  have r12 := r10.ap r3 d11
  have r13 := r12.ap r9 d7
  have r14 := r13.ap r2 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  exact r15.weaken (n:=2700) (by decide)


end
end Fusion.Bridge
