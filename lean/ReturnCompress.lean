import ReturnCounts

namespace ReturnLaw

variable {α : Type} [DecidableEq α]

def shrink (d : Nat) : Nat → List α → List α
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, x :: xs =>
    let m := hits (x :: xs) fun a => decide (a = x)
    List.replicate (m/d) x ++ shrink d fuel (xs.filter fun a => decide (a ≠ x))

theorem filterOne (xs : List α) (q : α → Bool) (x : α) :
    hits xs q = (if q x then hits xs (fun a => decide (a = x)) else 0) +
      hits (xs.filter fun a => decide (a ≠ x)) q := by
  rw [← hitsSplit xs q (fun a => decide (a = x))]
  congr 1
  · cases e : q x with
    | true =>
      apply hitsCongr
      intro y _
      by_cases h : y = x <;> simp [h, e]
    | false =>
      apply hitsNone
      intro y _
      by_cases h : y = x <;> simp [h, e]
  · simp [hits, List.filter_filter]

theorem filterDiv {d : Nat} {xs : List α}
    (h : ∀ a, d ∣ hits xs (fun b => decide (b = a))) (x a : α) :
    d ∣ hits (xs.filter fun b => decide (b ≠ x)) (fun b => decide (b = a)) := by
  by_cases e : a = x
  · rw [hitsNone]
    · exact Nat.dvd_zero _
    · simp [e]
  · have ha := h a
    rwa [filterOne _ _ x, ite_eq_right (by simp [Ne.symm e]), Nat.zero_add] at ha

omit [DecidableEq α] in
theorem hitsReplicate (n : Nat) (x : α) (q : α → Bool) :
    hits (List.replicate n x) q = if q x then n else 0 := by
  cases h : q x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  case true =>
    rw [hitsAll, List.length_replicate]
    simp only [List.mem_replicate]
    rintro _ ⟨_,rfl⟩
    exact h
  case false =>
    apply hitsNone
    simp only [List.mem_replicate]
    rintro _ ⟨_,rfl⟩
    simp [h]

theorem shrinkCount {d fuel : Nat} {xs : List α} (hle : xs.length ≤ fuel)
    (h : ∀ a, d ∣ hits xs (fun b => decide (b = a))) (q : α → Bool) :
    hits xs q = d * hits (shrink d fuel xs) q := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, shrink, hits]
  | succ k ih =>
    cases xs with
    | nil => simp [shrink, hits]
    | cons x xs =>
      have rest : (x :: xs).filter (fun b => decide (b ≠ x)) =
          xs.filter (fun b => decide (b ≠ x)) := by simp
      have hd := filterDiv h x
      rw [rest] at hd
      have ht := ih (Nat.le_trans (List.length_filter_le _ xs) (Nat.le_of_succ_le_succ hle)) hd
      rw [filterOne _ q x, rest, ht, shrink, hitsAppend, hitsReplicate, Nat.mul_add]
      cases e : q x <;> simp [Nat.mul_div_cancel' (h x)]

end ReturnLaw
