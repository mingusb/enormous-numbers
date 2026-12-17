import ColorDyadic

namespace TreeColors
noncomputable section
namespace Dyadic

theorem inner {n p q i} (h : Inside n p q i) : Inside n p q (i+1) := by
  have u := growth i
  have pos : 0 < stride i := by omega
  have a := Nat.mul_lt_mul_of_pos_right h.1 pos
  have b := Nat.mul_lt_mul_of_pos_right h.2 pos
  have t := Nat.mul_le_mul_right (q*q^n) (by omega : 2 ≤ stride i)
  unfold Inside
  rw [split,num]
  constructor <;> grind

theorem nested {n p q i j} (h : Inside n p q i) (l : i ≤ j) : Inside n p q j := by
  induction l with
  | refl => exact h
  | step _ ih => exact inner ih

theorem witness {n i} (h : n ≤ phase i) : Inside n (num i) (den i) (i+1) := by
  have a := (growth i).1
  have e : 2 * (den i * den i^n) < den (i+1) := by
    rw [den]
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < den i)
      (by omega : n+2 ≤ phase i + 3))
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm 2,Nat.mul_comm (den i) (den i^n)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos
      (Nat.pow_pos (by omega)) (by omega))
  unfold Inside
  rw [split] at e
  rw [split,num]
  constructor <;> grind

theorem attained (n) : Good n (least n) ∧ ∀ q, Good n q → least n ≤ q := by
  apply minimumSpec
  have x := (growth (start n)).1
  exact ⟨den (start n),by omega,num (start n),_,witness ((current _).2 n (Nat.le_refl _))⟩

def Miss (n p q i : Nat) :=
  p * den i * q^n + den i ≤ num i * q * q^n ∨
  (num i+1) * q * q^n + den i ≤ p * den i * q^n

theorem misses {n p q i} (h : Miss n p q i) : Miss n p q (i+1) := by
  have u := growth i
  have t := Nat.mul_le_mul_right (q*q^n) (by omega : 2 ≤ stride i)
  unfold Miss
  rw [split,num]
  rcases h with a|a
  · have := Nat.mul_le_mul_right (stride i) a
    left; grind
  · have := Nat.mul_le_mul_right (stride i) a
    right; grind

theorem incompatible {n p q i j} (h : Miss n p q i) (l : Inside n p q j) : False := by
  have a := nested l (Nat.le_max_right i j)
  have v (k) (r : i ≤ k) : Miss n p q k := by
    induction r with
    | refl => exact h
    | step _ ih => exact misses ih
  have u := v _ (Nat.le_max_left i j)
  unfold Miss at u
  unfold Inside at a
  grind

theorem separates {n p q i : Nat} (a : 2 ≤ q) (b : q < den i)
    (c : 2 * den i ≤ q^n) : Miss n p q (i+1) := by
  have e : num i*q ≠ p*den i := by
    intro v
    have d := (reduced i).dvd_of_dvd_mul_left (v ▸ Nat.dvd_mul_left _ _ : den i ∣ num i * q)
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) d) b
  have u := (growth i).2
  have f := Nat.mul_le_mul_right (q^n) (by omega : 4*q ≤ stride i)
  have g := Nat.mul_le_mul_right (stride i) c
  unfold Miss
  rw [split,num]
  rcases Nat.lt_or_gt_of_ne e with t|t
  · right
    have v := Nat.mul_le_mul_right (stride i * q^n) (show num i*q+1 ≤ p*den i from t)
    grind
  · left
    have v := Nat.mul_le_mul_right (stride i * q^n) (show p*den i+1 ≤ num i*q from t)
    grind

end Dyadic

end
end TreeColors
