import KineticCounting

namespace Kinetic
open Classical
noncomputable section

theorem positive (l) : 0 < total l := by
  induction l with
  | nil => rw [total];decide
  | cons a l ih => rw [total]; exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem weight {l f} (h : f ∈ l) : active f < total l := by
  induction l with
  | nil => simp at h
  | cons g l ih =>
    rw [total]
    rcases List.mem_cons.mp h with e|q
    · subst f
      have p := Nat.mul_le_mul_left (active g) (positive l.tail)
      rw [Nat.mul_one] at p
      have t := positive l
      omega
    exact Nat.lt_of_lt_of_le (ih q) (Nat.le_add_right _ _)

theorem minimumStates (l) : l.length < total l := by
  induction l with
  | nil => exact positive _
  | cons g l ih =>
    rw [total,List.length_cons]
    have p : 0 < active g := Nat.pow_pos (by decide)
    have q := Nat.mul_pos p (positive l.tail)
    omega

theorem retain {x l} (w : x ∈ l) : x ∈ spawn l := by
  unfold spawn
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ w))

theorem survives {x n m} (b : n ≤ m) (w : x ∈ row n) : x ∈ row m := by
  induction b with
  | refl => exact w
  | step _ ih => exact retain ih

theorem feedback (n) : 2 ^ heat n < heat (n+1) := by
  have h : (fun _ => digit (heat n)) ∈ row (n+1) := by
    rw [row,spawn]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have a := weight h
  unfold active lamps at a
  rw [valueDigit] at a
  exact a

theorem hot (n) : n < heat n := by
  induction n with
  | zero => exact positive _
  | succ n ih => exact Nat.lt_trans (Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self) (feedback n)

theorem later {n m} (e : n ≤ m) : heat n ≤ heat m := by
  induction e with
  | refl => exact Nat.le_refl _
  | step e ih => exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self (feedback _)))

theorem clock (k) : pulse k < pulse (k+1) := hot (pulse k)

theorem charged {k n} (h : k ≤ n) : pulse k ≤ pulse n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (clock _))

theorem gain (k) : 2 ^ pulse k < pulse (k+1) := by
  cases k with
  | zero => exact Nat.lt_trans (by change 1 < 8;decide) (minimumStates starts)
  | succ k =>
    exact Nat.lt_of_lt_of_le (feedback (pulse k)) (later (clock k))

theorem energy : 2^(2^64) < pulse 4 := by
  have a : 8 < pulse 1 := minimumStates starts
  have b : 64 < pulse 2 :=
    Nat.lt_trans (by decide : 64 < 2^8) (Nat.lt_trans (Nat.pow_lt_pow_right (by decide) a) (gain 1))
  have c := Nat.lt_trans (Nat.pow_lt_pow_right (a:=2) (by decide) b) (gain 2)
  have d := Nat.lt_trans (Nat.pow_lt_pow_right (a:=2) (by decide) c) (gain 3)
  exact d

end
end Kinetic
