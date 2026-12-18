import ReturnKummer

namespace ReturnLaw

theorem leastIndex {p : Nat → Prop} {i : Nat} (hi : p i) :
    ∃ j, p j ∧ ∀ k, p k → j ≤ k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ p j
    · obtain ⟨j,hj,hp⟩ := h
      exact ih j hj hp
    · exact ⟨i,hi,fun k hk => Nat.le_of_not_gt fun lt => h ⟨k,lt,hk⟩⟩

theorem headsAppend (x y : Tape) : heads (x++y) = heads x + heads y := by
  induction x with
  | nil => simp [heads]
  | cons b x ih => simp [heads, ih, Nat.add_assoc]

theorem atSplit {x y : Tape} {m : Nat} (hx : x.length = 2*m) :
    home (x++y) m = true ↔ heads x = m := by
  simp [home, hx]

theorem reset {x y : Tape} {m : Nat} (hx : x.length = 2*m) (h : heads x = m)
    (j : Nat) : home (x++y) (m+j) = home y j := by
  unfold home
  rw [Nat.mul_add, List.take_append, List.take_of_length_le (by omega), hx, headsAppend, h]
  simp

def Vis (n : Nat) (R : Nat → Prop) (w : Tape) : Prop :=
  ∀ j, j < n → R j → home w (j+1) = true

theorem segment {n i : Nat} {R : Nat → Prop} (hi : i < n) (hr : R i)
    (hmin : ∀ k, k < n ∧ R k → i ≤ k)
    {x y : Tape} (hx : x.length = 2*(i+1)) :
    Vis n R (x++y) ↔ heads x = i+1 ∧ Vis (n-(i+1)) (fun j => R (i+1+j)) y := by
  constructor
  · intro h
    have e := (atSplit (y := y) hx).mp (h i hi hr)
    refine ⟨e, fun j hj hR => ?_⟩
    rw [← reset hx e, ← Nat.add_assoc]
    exact h _ (by omega) hR
  · rintro ⟨e,b⟩ j hj hR
    have hig := hmin j ⟨hj,hR⟩
    by_cases he : j = i
    · rw [he]; exact (atSplit hx).mpr e
    · have hj' : j = i+1+(j-(i+1)) := by omega
      rw [hj'] at hR ⊢
      rw [Nat.add_assoc, reset hx e]
      exact b _ (by omega) hR

theorem factor (n : Nat) (R : Nat → Prop) [DecidablePred (Vis n R)] :
    2^ones n ∣ hits (words (2*n)) (fun w => decide (Vis n R w)) := by
  classical
  induction n using Nat.strongRecOn generalizing R with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ R j
    · obtain ⟨j,hj⟩ := h
      obtain ⟨i,⟨hi,hr⟩,hm⟩ := leastIndex (p := fun k => k < n ∧ R k) (i := j) hj
      let m := i+1
      let l := n-m
      let S := fun j => R (m+j)
      have nn : n = m+l := by unfold l m; omega
      have e : hits (words (2*n)) (fun w => decide (Vis n R w)) =
          central m * hits (words (2*l)) (fun w => decide (Vis l S w)) := by
        rw [show 2*n = 2*m + 2*l by omega]
        apply block
        intro x y hx _
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        exact segment hi hr hm hx
      rw [e]
      have e' : ones n ≤ ones m + ones l := nn.symm ▸ subadd m l
      apply Nat.dvd_trans (Nat.pow_dvd_pow _ e')
      rw [Nat.pow_add]
      exact Nat.mul_dvd_mul (exactCenter m).dvd (ih l (by unfold m at nn; omega) S)
    · rw [hitsAll (by
        intro x _
        exact decide_eq_true fun k hk hr => False.elim (h ⟨k,hk,hr⟩)), wordsLength]
      exact Nat.pow_dvd_pow _ (by have := digitLimit n; omega)

end ReturnLaw
