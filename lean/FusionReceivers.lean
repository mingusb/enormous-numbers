import FusionGauges

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
def closes {A : Type _} (g : List A → List (List A)) :=
  g [] = [[]] ∧ ∀ x l, g (x::l) = g l ++ (g l).map (x :: ·)

theorem selectable {A : Type _} (g : List A → List (List A)) :
    closes g ↔ g = selections := by
  constructor
  · rintro ⟨f,z⟩
    funext l
    induction l with
    | nil => exact f
    | cons a l h => rw [z,h];rfl
  rintro rfl
  exact ⟨rfl,fun _ _ => rfl⟩

theorem closesReady {A : Type _} [Vessel A] {k} (da : Domain A k) : Source (@closes A) (k+80) := by
  intro α β
  let s := openLab α β
  let s1 := push s ((List A) → (List (List A)))
  have r2 := here s ((List A) → (List (List A)))
  have r3 := (da.emptyList).use s1
  have d4 := da.list
  have d5 := d4.list
  have r6 := r2.ap r3 d5
  have r7 := (d4.emptyList).use s1
  have r8 := r3.cons r7
  have r9 := r6.test r8
  let s10 := push s1 A
  have r11 := here s1 A
  let s12 := push s10 (List A)
  have r13 := here s10 (List A)
  have r14 := r11.under (List A)
  have r15 := r14.cons r13
  have r16 := r2.under A
  have r17 := r16.under (List A)
  have r18 := r17.ap r15 d5
  have r19 := r17.ap r13 d5
  have r21 := here s12 (List A)
  have r22 := r14.under (List A)
  have r23 := r22.cons r21
  have r24 := d4.lam d4 r23
  have r25 := (d4.map d4).use s12
  have d26 := d5.fn d5
  have r27 := r25.ap r24 d26
  have r28 := r27.ap r19 d5
  have r29 := (d4.append).use s12
  have r30 := r29.ap r19 d26
  have r31 := r30.ap r28 d5
  have r32 := r18.test r31
  have r33 := d4.all r32
  have r34 := da.all r33
  have r35 := r9.both r34
  have d36 := d4.fn d5
  have r37 := d36.lam Domain.logic r35
  exact r37.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem selectionsReady {A : Type _} [Vessel A] {k} (da : Domain A k) :
    Source (@selections A) (k+102) := by
  have e := (da.list.fn da.list.list).cutoff (closesReady da) selectable
  exact e.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem readoutReady : Source (@readout Site) 240 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 Site
  have r4 := here s1 Site
  let s5 := push s3 Site
  have r6 := here s3 Site
  have r8 := here s5 (Site → (Site → Prop))
  have r9 := r4.under Site
  have r10 := r9.under (Site → (Site → Prop))
  have d11 := site.fn Domain.logic
  have r12 := r8.ap r10 d11
  have r13 := r6.under (Site → (Site → Prop))
  have r14 := r12.ap r13 Domain.logic
  have d15 := site.fn d11
  have r16 := d15.lam Domain.logic r14
  have r17 := (d15.filter).use s5
  have d18 := d15.list
  have d19 := d18.fn d18
  have r20 := r17.ap r16 d19
  have r21 := r2.under Site
  have r22 := r21.under Site
  have r23 := r20.ap r22 d18
  have r24 := r8.ap r13 d11
  have r25 := r24.ap r10 Domain.logic
  have r26 := d15.lam Domain.logic r25
  have r27 := r17.ap r26 d19
  have r28 := r27.ap r22 d18
  have r29 := r23.pair r28
  have d30 := d18.prod d18
  have r31 := site.lam d30 r29
  have d32 := site.fn d30
  have r33 := site.lam d32 r31
  have d34 := site.fn d32
  have r35 := d18.lam d34 r33
  exact r35.weaken (n:=240) (by decide)

theorem cardsReady : Source (@cards Site) 400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  have d3 := site.fn Domain.logic
  have d4 := site.fn d3
  have r5 := (selectionsReady d4).use s1
  have d6 := d4.list
  have d7 := d6.list
  have r8 := r5.ap r2 d7
  have r9 := (pairings d6 d6).use s1
  have d10 := d6.prod d6
  have d11 := d10.list
  have d12 := d7.fn d11
  have r13 := r9.ap r8 d12
  have r14 := r13.ap r8 d11
  have r15 := d6.lam d11 r14
  exact r15.weaken (n:=400) (by decide)

theorem plugsReady : Source (@plugs Site) 500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  have r3 := cardsReady.use s1
  have d4 := site.fn Domain.logic
  have d5 := site.fn d4
  have d6 := d5.list
  have d7 := d6.prod d6
  have d8 := d7.list
  have r9 := r3.ap r2 d8
  have r10 := (pairings d7 d7).use s1
  have d11 := d7.prod d7
  have d12 := d11.list
  have d13 := d8.fn d12
  have r14 := r10.ap r9 d13
  have r15 := r14.ap r9 d12
  have r16 := (pairings d7 d11).use s1
  have d17 := d7.prod d11
  have d18 := d17.list
  have d19 := d12.fn d18
  have r20 := r16.ap r9 d19
  have r21 := r20.ap r15 d18
  have r22 := d6.lam d18 r21
  exact r22.weaken (n:=500) (by decide)

theorem pathsReady : Source (@path Site) 500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r4 := here s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  let s5 := push s3 Site
  have r6 := here s3 Site
  let s7 := push s5 Site
  have r8 := here s5 Site
  let s9 := push s7 Site
  have r10 := here s7 Site
  let s11 := push s9 Site
  have r12 := here s9 Site
  have r13 := readoutReady.use s11
  have r14 := r2.under (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r15 := r14.under Site
  have r16 := r15.under Site
  have r17 := r16.under Site
  have r18 := r17.under Site
  have d19 := site.fn Domain.logic
  have d20 := site.fn d19
  have d21 := d20.list
  have d22 := d21.prod d21
  have d23 := site.fn d22
  have d24 := site.fn d23
  have r25 := r13.ap r18 d24
  have r26 := r6.under Site
  have r27 := r26.under Site
  have r28 := r27.under Site
  have r29 := r25.ap r28 d23
  have r30 := r10.under Site
  have r31 := r29.ap r30 d22
  have r32 := r25.ap r30 d23
  have r33 := r8.under Site
  have r34 := r33.under Site
  have r35 := r32.ap r34 d22
  have r36 := r32.ap r12 d22
  have r37 := r35.pair r36
  have r38 := r31.pair r37
  have d39 := d22.prod d22
  have d40 := d22.prod d39
  have r41 := (d40.mem).use s11
  have d42 := d40.list
  have d43 := d42.fn Domain.logic
  have r44 := r41.ap r38 d43
  have r45 := r4.under Site
  have r46 := r45.under Site
  have r47 := r46.under Site
  have r48 := r47.under Site
  have r49 := r44.ap r48 Domain.logic
  have r50 := site.lam Domain.logic r49
  have r51 := site.lam d19 r50
  have r52 := site.lam d20 r51
  have d53 := site.fn d20
  have r54 := site.lam d53 r52
  have d55 := site.fn d53
  have r56 := d42.lam d55 r54
  have d57 := d42.fn d55
  have r58 := d21.lam d57 r56
  exact r58.weaken (n:=500) (by decide)

theorem soundReady : Source (@sound Site) 600 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r4 := here s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  let s5 := push s3 Site
  have r6 := here s3 Site
  let s7 := push s5 Site
  have r8 := here s5 Site
  have r9 := pathsReady.use s7
  have r10 := r2.under (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r11 := r10.under Site
  have r12 := r11.under Site
  have d13 := site.fn Domain.logic
  have d14 := site.fn d13
  have d15 := d14.list
  have d16 := d15.prod d15
  have d17 := d16.prod d16
  have d18 := d16.prod d17
  have d19 := d18.list
  have d20 := site.fn d14
  have d21 := site.fn d20
  have d22 := d19.fn d21
  have r23 := r9.ap r12 d22
  have r24 := r4.under Site
  have r25 := r24.under Site
  have r26 := r23.ap r25 d21
  have r27 := r6.under Site
  have r28 := r26.ap r27 d20
  have r29 := r28.ap r8 d14
  have r30 := (accReady site).use s7
  have r31 := r30.ap r29 d13
  have r32 := r31.ap r27 Domain.logic
  have r33 := site.lam Domain.logic r32
  have r34 := site.lam d13 r33
  have r35 := d19.lam d14 r34
  have d36 := d19.fn d14
  have r37 := d15.lam d36 r35
  exact r37.weaken (n:=600) (by decide)

theorem surveyReady : Source (@survey Site) 900 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 (List (Site → (Site → Prop)))
  have r8 := here s5 (List (Site → (Site → Prop)))
  have r9 := soundReady.use s7
  have d10 := site.fn Domain.logic
  have d11 := site.fn d10
  have d12 := d11.list
  have d13 := d12.prod d12
  have d14 := d13.prod d13
  have d15 := d13.prod d14
  have d16 := d15.list
  have d17 := d16.fn d11
  have r18 := r9.ap r8 d17
  have r19 := plugsReady.use s7
  have r20 := r19.ap r8 d16
  have r21 := (selectionsReady d15).use s7
  have d22 := d16.list
  have r23 := r21.ap r20 d22
  have r24 := (d16.map d11).use s7
  have d25 := d22.fn d12
  have r26 := r24.ap r18 d25
  have r27 := r26.ap r23 d12
  have r28 := (d11.append).use s7
  have d29 := d12.fn d12
  have r30 := r28.ap r8 d29
  have r31 := r30.ap r27 d12
  have r32 := d12.lam d12 r31
  have r33 := Domain.num.lam d29 r32
  have r34 := r2.under Nat
  have r35 := r4.iterate r34 r33 d12 (fun i => survey i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r36 := Domain.num.lam d12 r35
  have d37 := Domain.num.fn d12
  have r38 := d12.lam d37 r36
  exact r38.weaken (n:=900) (by decide)

theorem tapesReady : Source (@tapes Site) 600 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 (Nat → Site)
  have r4 := here s1 (Nat → Site)
  let s5 := push s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r6 := here s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := r4.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r10 := r9.under Nat
  have r11 := r10.ap r8 site
  have r12 := readoutReady.use s7
  have r13 := r2.under (Nat → Site)
  have r14 := r13.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r15 := r14.under Nat
  have d16 := site.fn Domain.logic
  have d17 := site.fn d16
  have d18 := d17.list
  have d19 := d18.prod d18
  have d20 := site.fn d19
  have d21 := site.fn d20
  have r22 := r12.ap r15 d21
  have r23 := r22.ap r11 d20
  have r24 := r23.ap r11 d19
  have r25 := (d19.mem).use s7
  have d26 := d19.list
  have d27 := d26.fn Domain.logic
  have r28 := r25.ap r24 d27
  have r29 := r6.under Nat
  have r30 := r28.ap r29 Domain.logic
  have r31 := Domain.num.lam Domain.logic r30
  have d32 := Domain.num.fn Domain.logic
  have r33 := d26.lam d32 r31
  have r34 := cardsReady.use s3
  have r35 := r34.ap r13 d26
  have r36 := (selectionsReady d19).use s3
  have d37 := d26.list
  have r38 := r36.ap r35 d37
  have r39 := (d26.map d32).use s3
  have d40 := d32.list
  have d41 := d37.fn d40
  have r42 := r39.ap r33 d41
  have r43 := r42.ap r38 d40
  have d44 := Domain.num.fn site
  have r45 := d44.lam d40 r43
  have d46 := d44.fn d40
  have r47 := d18.lam d46 r45
  exact r47.weaken (n:=600) (by decide)


end
end Fusion.Bridge
