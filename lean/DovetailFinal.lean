import DovetailRead

namespace Dovetail

open Classical

theorem still {p : Job} {s t} (h : run p s = none) (a : s ≤ t) :
    run p t = none := by
  induction a with
  | refl => exact h
  | step _ ih => rw [run,ih];rfl

theorem earliest {p : Job} {r} (e : run p r = none) :
    run p (rewind p r) = none ∧ ∀ j, run p j = none → rewind p r ≤ j := by
  induction r with
  | zero => exact ⟨e,fun j _ => Nat.zero_le j⟩
  | succ t ih =>
    rw [rewind]
    split
    next h => exact ih (Option.isNone_iff_eq_none.mp h)
    next h =>
      refine ⟨e,fun j a => Nat.lt_of_not_ge fun l => h ?_⟩
      rw [still a l]
      rfl

theorem delay_spec {p : Job} (s : Stops p) :
    run p (delay p) = none ∧ ∀ j, run p j = none → delay p ≤ j := by
  rw [delay,dite_eq_left s]
  exact earliest (choose_spec s)

theorem latest_le {ps : List Job} {r} :
    latest ps ≤ r ↔ ∀ p ∈ ps, p.cost + delay p ≤ r := by
  induction ps with
  | nil => simp [latest]
  | cons x xs ih => simp only [latest,Nat.max_le,ih,List.forall_mem_cons]

def Final (w r : Nat) : Prop :=
  w ≤ r ∧ ∀ p : Job, p.valid → p.cost < w → Stops p → run p (r-p.cost) = none

/-- The prescribed round is exactly the earliest one at which the
protected prefix has all been admitted and will never change again. -/
theorem cutoff {w r} : finish w ≤ r ↔ Final w r := by
  rw [finish,Nat.max_le,latest_le]
  constructor
  · rintro ⟨l,z⟩
    refine ⟨l,fun p h c s => still (delay_spec s).1 ?_⟩
    have a := z p (memRoster.mpr ⟨h,c⟩)
    omega
  · rintro ⟨l,z⟩
    refine ⟨l,fun p hp => ?_⟩
    obtain ⟨h,c⟩ := memRoster.mp hp
    by_cases s : Stops p
    · have a := (delay_spec s).2 _ (z p h c s)
      omega
    · rw [delay,dite_eq_right s]
      omega

theorem width_le (w : Nat) : w ≤ finish w := Nat.le_max_left _ _

theorem solves {p : Job} (h : p.valid) {w} (c : p.cost < w) {r} (l : finish w ≤ r) :
    (output r).testBit (address p) = true ↔ Stops p := by
  have z := cutoff.mp l
  rw [bitAt h (Nat.lt_of_lt_of_le c z.1),Option.isNone_iff_eq_none]
  exact ⟨fun e => ⟨_,e⟩,z.2 p h c⟩

theorem settles {p : Job} (h : p.valid) {w} (c : p.cost < w) :
    (record w).testBit (address p) = true ↔ Stops p :=
  solves h c (Nat.le_refl _)

theorem notSooner {w r} (a : w ≤ r) (b : r < finish w) :
    ∃ p : Job, p.valid ∧ p.cost < w ∧ (output r).testBit (address p) = false ∧
      (record w).testBit (address p) = true := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le.mpr b
  refine cutoff.mpr ⟨a,fun p h c s => ?_⟩
  have e := bitAt h (Nat.lt_of_lt_of_le c a)
  by_cases z : run p (r-p.cost) = none
  · exact z
  · exact False.elim (no ⟨p,h,c,e.trans (by cases f : run p (r-p.cost) with
      | none => exact False.elim (z f)
      | some _ => rfl), (settles h c).mpr s⟩)

end Dovetail
