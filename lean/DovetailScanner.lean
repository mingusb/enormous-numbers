import DovetailLocation

namespace Dovetail

/-- The leading bit marks the earliest observation. Thus the integer
itself tells a reader how to align the historical rows. -/
theorem occupied (r) (h : 0 < r) : (output r).log2 + 1 = (trace r).length := by
  cases r with
  | zero => cases h
  | succ t =>
    obtain ⟨a,b⟩ := bitLength t
    have u : 0 < output (t+1) := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) a
    have k : (trace (t+1)).length - 1 + 1 = (trace (t+1)).length := by
      obtain ⟨q,e⟩ := highBit t
      rw [e,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    have w := (Nat.log2_eq_iff (k:=(trace (t+1)).length-1) (Nat.ne_of_gt u)).mpr
      ⟨a,by rw [k]; exact b⟩
    rw [w,k]

theorem timeEnd (r) (h : 0 < r) : r ≤ ((output r).log2 + 2).log2 := by
  have a : (roster r).length ≤ (trace r).length := by
    cases r with
    | zero => exact Nat.le_refl _
    | succ i => rw [trace,List.length_append,roundSize];exact Nat.le_add_right _ _
  rw [Nat.le_log2 (by omega),Nat.add_assoc (output r).log2 1 1 |>.symm,occupied r h]
  exact Nat.le_trans (rosterBound r) (Nat.succ_le_succ a)

theorem traceMono {u v} (l : u ≤ v) : (trace u).length ≤ (trace v).length := by
  obtain ⟨z,e⟩ := history l
  rw [e,List.length_append]
  exact Nat.le_add_left _ _

/-- Past the last row, natural subtraction saturates at zero. Thus
the reader repeats the final observation at every later date. -/
theorem deposited {p : Job} (h : p.valid) {r} (c : p.cost < r) {t} (u : 0 < t) :
    digit (output r) p t = true ↔ run p (min t (r-p.cost)) = none := by
  rw [digit,occupied r (by omega),location h,← traceCount]
  by_cases z : p.cost+t ≤ r
  · rw [previousBit h (by omega : p.cost < p.cost+t) z,
      Nat.add_sub_cancel_left,Nat.min_eq_left (by omega),Option.isNone_iff_eq_none]
  · rw [Nat.sub_eq_zero_of_le (traceMono (by omega : r ≤ p.cost+t)),Nat.zero_add,
      bitAt h c,Nat.min_eq_right (by omega),Option.isNone_iff_eq_none]

theorem search {f : Nat → Bool} {k : Nat} (h : ∀ i, 0 < i → (f i = true ↔ k ≤ i))
    (lo hi : Nat) (u : 0 < lo) (a : lo ≤ k) (b : k ≤ hi) : bisect f lo hi = k := by
  rw [bisect]
  by_cases e : lo < hi
  · rw [ite_eq_left e]
    dsimp only
    split
    next yes => exact search h _ _ u a ((h _ (by omega)).mp yes)
    next no =>
      have v := mt (h _ (show 0 < (lo+hi)/2 by omega)).mpr no
      exact search h _ _ (by omega) (by omega) b
  · rw [ite_eq_right e]
    omega
termination_by hi-lo
decreasing_by all_goals omega

end Dovetail
