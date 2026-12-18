import ReturnJoint
import ReturnCompress

namespace ReturnLaw

def sample (ns : List Nat) : List Ticket :=
  shrink (2^savings ns) (pool ns).length (pool ns)

theorem scaled (ns : List Nat) (q : Ticket → Bool) :
    hits (pool ns) q = 2^savings ns * hits (sample ns) q :=
  shrinkCount (Nat.le_refl _) (divisible ns) q

theorem sampleSize (ns : List Nat) : (sample ns).length = 2^cost ns := by
  have hs := scaled ns (fun _ => true)
  rw [hitsAll (by intros; rfl), hitsAll (by intros; rfl), fullSize,
    account, Nat.pow_add] at hs
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hs.symm

theorem represents (ns : List Nat) : Exact (pool ns) (sample ns) := by
  refine ⟨by rw [sampleSize]; exact Nat.pow_pos (by decide), fun q => ?_⟩
  rw [sampleSize, scaled, fullSize, account, Nat.pow_add]
  ac_rfl

def Terminal (ns : List Nat) (m : Nat) : Prop :=
  0 < m ∧ ∃ h : Nat, h ≤ m ∧ hits (pool ns) allHome * m = h * (pool ns).length

theorem forget {ns : List Nat} {m : Nat} (h : Feasible ns m) : Terminal ns m := by
  obtain ⟨ys,⟨hp,hq⟩,rfl⟩ := h
  exact ⟨hp, hits ys allHome, List.length_filter_le _ _, hq allHome⟩

theorem obstruct {ns : List Nat} {m : Nat} (h : Terminal ns m) :
    0 < m ∧ 2^cost ns ∣ m := by
  obtain ⟨hp,r,_,eq⟩ := h
  obtain ⟨a,ha⟩ := finalSharp ns
  rw [ha, fullSize, account, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm r] at eq
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  rw [Nat.mul_comm r] at e
  exact ⟨hp, stripOdds _ a m ⟨_, e⟩⟩

theorem realize {ns : List Nat} {m : Nat} (h : 0 < m ∧ 2^cost ns ∣ m) :
    Feasible ns m := by
  obtain ⟨hp,k,rfl⟩ := h
  let doCopy := fun _ : Nat => sample ns
  let ys := (List.range k).flatMap doCopy
  have hy : ys.length = 2^cost ns * k := by
    rw [show ys = _ from rfl, gridLength (List.range k) doCopy (2^cost ns)
      (fun _ _ => sampleSize ns), List.length_range, Nat.mul_comm]
  refine ⟨ys, ⟨hy.symm ▸ hp, ?_⟩, hy⟩
  intro q
  have hl : hits (List.range k) (fun _ => true) = k := by
    rw [hitsAll (by intros; rfl), List.length_range]
  have hh : hits ys q = k * hits (sample ns) q := by
    unfold ys
    rw [grid _ _ q (fun _ => true) (hits (sample ns) q) (fun _ _ => rfl), hl]
  rw [hh, hy, ← sampleSize, Nat.mul_comm (sample ns).length, Nat.mul_left_comm,
    (represents ns).2, Nat.mul_assoc]

theorem complete (ns : List Nat) (m : Nat) :
    Feasible ns m ↔ 0 < m ∧ 2^cost ns ∣ m :=
  ⟨fun h => obstruct (forget h), realize⟩

theorem oneQuestion (ns : List Nat) (m : Nat) : Terminal ns m ↔ Feasible ns m :=
  ⟨fun h => realize (obstruct h), forget⟩

theorem firstHit (p : Nat → Bool) {k n : Nat} (hk : k < n) (yes : p k = true)
    (no : ∀ i, i < k → p i ≠ true) : (List.range n).find? p = some k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : (List.range k).find? p = none :=
    List.find?_eq_none.mpr fun i hi => no i (List.mem_range.mp hi)
  rw [List.range_add, List.range_succ, List.find?_append, List.find?_append, hf,
    List.find?_cons_of_pos yes]
  rfl

theorem optimum (ns : List Nat) : price ns = 2^cost ns := by
  classical
  have hu : 2^cost ns ≤ (pool ns).length := by
    rw [fullSize, account]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold price
  rw [firstHit _ (Nat.lt_succ_of_le hu)]
  · rfl
  · exact decide_eq_true ((complete ns _).mpr ⟨Nat.pow_pos (by decide), Nat.dvd_refl _⟩)
  · intro i hi hp
    have hd := (complete ns i).mp (of_decide_eq_true hp)
    exact Nat.not_le_of_gt hi (Nat.le_of_dvd hd.1 hd.2)

end ReturnLaw
