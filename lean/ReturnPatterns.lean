import ReturnSegments

namespace ReturnLaw

def miss (b : List Nat) (w : Tape) : Bool :=
  b.all fun i => !home w (i+1)

theorem signedFactor (n : Nat) (R : Nat → Prop) [DecidablePred (Vis n R)]
    (b : List Nat) (hb : ∀ i ∈ b, i < n) :
    2^ones n ∣ hits (words (2*n)) (fun w => decide (Vis n R w) && miss b w) := by
  classical
  induction b generalizing R with
  | nil => simpa [miss] using factor n R
  | cons i b ih =>
    have hi := hb i (by simp)
    have h := fun j (hj : j ∈ b) => hb j (by simp [hj])
    let p := fun w => decide (Vis n R w) && miss b w
    let q := fun w => home w (i+1)
    let S := fun j => R j ∨ i = j
    have pos : hits (words (2*n)) (fun w => p w && q w) =
        hits (words (2*n)) (fun w => decide (Vis n S w) && miss b w) := by
      apply hitsOfIff
      intro w _
      simp only [p, q, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨v,m⟩,hi'⟩
        refine ⟨?_,m⟩
        rintro j hj (r|rfl)
        · exact v _ hj r
        · exact hi'
      · rintro ⟨v,m⟩
        exact ⟨⟨fun j hj r => v j hj (.inl r),m⟩, v i hi (.inr rfl)⟩
    have neg : hits (words (2*n)) (fun w => p w && !q w) =
        hits (words (2*n)) (fun w => decide (Vis n R w) && miss (i :: b) w) := by
      apply hitsCongr
      intro w _
      simp only [p, q, miss, List.all_cons, Bool.and_assoc]
      rw [Bool.and_comm _ (!home w (i+1))]
    rw [← neg]
    apply (Nat.dvd_add_iff_right (pos.symm ▸ ih S h :
      2^ones n ∣ hits (words (2*n)) (fun w => p w && q w))).mpr
    rw [hitsSplit]
    exact ih R h

theorem reportLength (n : Nat) (w : Tape) : (report n w).length = n := by
  simp [report]

theorem getReport {n : Nat} {w : Tape} {i : Nat} (hi : i < n) :
    (report n w)[i]? = some (home w (i+1)) := by
  simp [report, hi]

theorem multiplicity (n : Nat) (t : Tape) :
    2^ones n ∣ hits (words (2*n)) (fun w => decide (report n w = t)) := by
  classical
  by_cases ht : t.length = n
  · let R := fun (i : Nat) => t[i]? = some true
    let b := (List.range n).filter (fun i => decide (t[i]? = some false))
    have hb : ∀ i, i ∈ b ↔ i < n ∧ t[i]? = some false := by simp [b]
    have eq : hits (words (2*n)) (fun w => decide (report n w = t)) =
        hits (words (2*n)) (fun w => decide (Vis n R w) && miss b w) := by
      apply hitsOfIff
      intro w _
      simp only [Bool.and_eq_true, decide_eq_true_eq, miss, List.all_eq_true, Bool.not_eq_true']
      constructor
      · intro he
        constructor
        · intro j hj r
          unfold R at r
          rw [← he, getReport hj] at r
          exact Option.some.inj r
        · intro j hj
          obtain ⟨hj',hf⟩ := (hb j).mp hj
          rw [← he, getReport hj'] at hf
          exact Option.some.inj hf
      · rintro ⟨pos,neg⟩
        apply List.ext_getElem (by rw [reportLength, ht])
        intro i hi hit
        have hn : i < n := by omega
        have e := getReport (w := w) hn
        rw [List.getElem?_eq_getElem hi] at e
        rw [Option.some.inj e]
        cases ha : t[i] with
        | false => exact neg i ((hb i).mpr ⟨hn, by rw [List.getElem?_eq_getElem hit, ha]⟩)
        | true => exact pos i hn (by unfold R; rw [List.getElem?_eq_getElem hit, ha])
    rw [eq]
    exact signedFactor n R b fun i hi => ((hb i).mp hi).1
  · rw [hitsNone]
    · exact Nat.dvd_zero _
    · intro w _ h
      rw [← of_decide_eq_true h, reportLength] at ht
      contradiction

end ReturnLaw
