import DovetailScanner

namespace Dovetail

theorem haltPositive {p : Job} (s : Stops p) : 0 < delay p := by
  have h := (delay_spec s).1
  cases e : delay p with
  | zero => rw [e] at h;cases h
  | succ => exact Nat.zero_lt_succ _

theorem recovered {p : Job} (h : p.valid) {r} (c : p.cost < r)
    (e : run p (r-p.cost) = none) : decode (output r) p = some (delay p) := by
  have s : Stops p := ⟨_,e⟩
  have a := (delay_spec s).2 _ e
  have u := haltPositive s
  have b := timeEnd r (by omega)
  rw [decode,location h,bitAt h c,ite_eq_left (Option.isNone_iff_eq_none.mpr e)]
  congr 1
  refine search ?_ _ _ (by decide) u (by omega)
  intro i z
  rw [deposited h c z]
  constructor
  · intro k
    exact Nat.le_trans ((delay_spec s).2 _ k) (Nat.min_le_left _ _)
  · intro k
    exact still (delay_spec s).1 (Nat.le_min.mpr ⟨k,a⟩)

theorem noReport {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    decode (output r) p = none ↔ run p (r-p.cost) ≠ none := by
  rw [decode,location h,bitAt h c]
  cases run p (r-p.cost) <;> simp

/-- Decoding works without knowing the chosen width or stopping round.
Only the correctness proof uses the condition that a job is covered. -/
theorem exactTime {p : Job} (h : p.valid) {w} (c : p.cost < w) :
    (decode (record w) p = none ↔ ¬ Stops p) ∧
      ∀ t, decode (record w) p = some t ↔
        run p t = none ∧ ∀ j, run p j = none → t ≤ j := by
  have l := Nat.lt_of_lt_of_le c (width_le w)
  by_cases s : Stops p
  · have e := (cutoff.mp (Nat.le_refl (finish w))).2 _ h c s
    have a : decode (record w) p = some (delay p) := recovered h l e
    rw [a]
    refine ⟨by simp [s],fun t => ?_⟩
    rw [Option.some.injEq]
    constructor
    · rintro rfl;exact delay_spec s
    · rintro ⟨r,k⟩
      exact Nat.le_antisymm ((delay_spec s).2 _ r) (k _ (delay_spec s).1)
  · have a : decode (record w) p = none :=
      (noReport h l).mpr fun e => s ⟨_,e⟩
    rw [a]
    exact ⟨⟨fun _ => s,fun _ => rfl⟩,fun t =>
      ⟨(fun e => nomatch e),fun q => False.elim (s ⟨t,q.1⟩)⟩⟩

end Dovetail
