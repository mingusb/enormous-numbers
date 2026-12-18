import FusionInstruments

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem plusMax (a b c : Nat) : a + max b c = max (a+b) (a+c) := by
  rw [Nat.add_comm,maxPlus,Nat.add_comm _ a,Nat.add_comm c a]

theorem pairings {A : Type _} {B : Type _} [Vessel A] [Vessel B] {k l} (da : Domain A k) (db : Domain B l) : Source (@Canopy.cross A B) (k+l+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s (List A)
  have r2 := here s (List A)
  let s3 := push s1 (List B)
  have r4 := here s1 (List B)
  let s5 := push s3 A
  have r6 := here s3 A
  have r8 := here s5 B
  have r9 := r6.under B
  have r10 := r9.pair r8
  have d11 := da.prod db
  have r12 := db.lam d11 r10
  have r13 := (db.map d11).use s5
  have d14 := db.list
  have d15 := d11.list
  have d16 := d14.fn d15
  have r17 := r13.ap r12 d16
  have r18 := r4.under A
  have r19 := r17.ap r18 d15
  have r20 := da.lam d15 r19
  have r21 := (da.flatMap d11).use s3
  have d22 := da.list
  have d23 := d22.fn d15
  have r24 := r21.ap r20 d23
  have r25 := r2.under (List B)
  have r26 := r24.ap r25 d15
  have r27 := d14.lam d15 r26
  have r28 := d22.lam d16 r27
  exact r28.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem combined {A : Type _} {B : Type _} [Vessel A] [Vessel B] {k l} (da : Domain A k) (db : Domain B l) : Source (@combinations A B) (2*(k+l)+300) := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (A → (A → B)))
  have r2 := here s (List (A → (A → B)))
  let s3 := push s1 (B → (B → B))
  have r4 := here s1 (B → (B → B))
  have d5 := da.fn db
  have d6 := da.fn d5
  have r7 := (pairings d6 d6).use s3
  have r8 := r2.under (B → (B → B))
  have d9 := d6.list
  have d10 := d6.prod d6
  have d11 := d10.list
  have d12 := d9.fn d11
  have r13 := r7.ap r8 d12
  have r14 := r13.ap r8 d11
  let s15 := push s3 ((A → (A → B)) × (A → (A → B)))
  have r16 := here s3 ((A → (A → B)) × (A → (A → B)))
  let s17 := push s15 A
  have r18 := here s15 A
  have r20 := here s17 A
  have r21 := r16.under A
  have r22 := r21.under A
  have r23 := r22.fst d6 d6
  have r24 := r18.under A
  have r25 := r23.ap r24 d5
  have r26 := r25.ap r20 db
  have r27 := r22.snd d6 d6
  have r28 := r27.ap r24 d5
  have r29 := r28.ap r20 db
  have r30 := r4.under ((A → (A → B)) × (A → (A → B)))
  have r31 := r30.under A
  have r32 := r31.under A
  have d33 := db.fn db
  have r34 := r32.ap r26 d33
  have r35 := r34.ap r29 db
  have r36 := da.lam db r35
  have r37 := da.lam d5 r36
  have r38 := d10.lam d6 r37
  have r39 := (d10.map d6).use s3
  have d40 := d11.fn d9
  have r41 := r39.ap r38 d40
  have r42 := r41.ap r14 d9
  have r43 := r27.ap r20 d5
  have r44 := r43.ap r24 db
  have r45 := r34.ap r44 db
  have r46 := da.lam db r45
  have r47 := da.lam d5 r46
  have r48 := d10.lam d6 r47
  have r49 := r39.ap r48 d40
  have r50 := r49.ap r14 d9
  have r51 := (d6.append).use s3
  have d52 := d9.fn d9
  have r53 := r51.ap r42 d52
  have r54 := r53.ap r50 d9
  have d55 := db.fn d33
  have r56 := d55.lam d9 r54
  have d57 := d55.fn d9
  have r58 := d9.lam d57 r56
  exact r58.weaken (by simp only [maxPlus,plusMax,Nat.max_le];omega)


end
end Fusion.Bridge
