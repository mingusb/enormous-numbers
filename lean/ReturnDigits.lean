import Init

namespace ReturnLaw

def ones (n : Nat) : Nat :=
  if n = 0 then 0 else ones (n/2) + n%2
termination_by n
decreasing_by omega

theorem onesZero : ones 0 = 0 := by rw [ones]; rfl

theorem onesEven (n : Nat) : ones (2*n) = ones n := by
  by_cases h : n = 0
  · rw [h, Nat.mul_zero]
  · rw [ones, ite_eq_right (by omega), show 2*n/2 = n by omega, show 2*n%2 = 0 by omega, Nat.add_zero]

theorem onesOdd (n : Nat) : ones (2*n+1) = ones n + 1 := by
  rw [ones, ite_eq_right (by omega), show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]

theorem digitLimit (n : Nat) : ones n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ones]
    split
    · omega
    · have := ih (n/2) (by omega); omega

theorem carry (n : Nat) :
    ∃ k a, n+1 = 2^k * (2*a+1) ∧ ones n + 1 = ones (n+1) + k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 2*(n/2)
    · let t := n/2
      have ht : n = 2*t := h
      exact ⟨0, t, by rw [ht, Nat.pow_zero, Nat.one_mul], by rw [ht, onesEven, onesOdd]⟩
    · let t := n/2
      obtain ⟨k,a,ha,hk⟩ := ih t (by unfold t; omega)
      have ht : n = 2*t+1 := by unfold t; omega
      refine ⟨k+1, a, ?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← ha]; omega
      · rw [ht, onesOdd, show 2*t+1+1 = 2*(t+1) by omega, onesEven]; omega

theorem stepLimit (n : Nat) : ones (n+1) ≤ ones n + 1 := by
  obtain ⟨_,_,_,h⟩ := carry n
  omega

theorem subadd (m n : Nat) : ones (m+n) ≤ ones m + ones n := by
  by_cases h : m+n = 0
  · rw [h, onesZero]; omega
  let a := m/2
  let b := n/2
  have ih := subadd a b
  have ma : m = 2*a ∨ m = 2*a+1 := by unfold a; omega
  have nb : n = 2*b ∨ n = 2*b+1 := by unfold b; omega
  rcases ma with ha|ha <;> rcases nb with hb|hb <;> rw [ha, hb]
  · rw [← Nat.mul_add, onesEven, onesEven, onesEven]; exact ih
  · rw [show 2*a+(2*b+1) = 2*(a+b)+1 by omega, onesOdd, onesEven, onesOdd]; omega
  · rw [show 2*a+1+2*b = 2*(a+b)+1 by omega, onesOdd, onesOdd, onesEven]; omega
  · rw [show 2*a+1+(2*b+1) = 2*(a+b+1) by omega, onesEven, onesOdd, onesOdd]
    have := stepLimit (a+b)
    omega
termination_by m+n
decreasing_by omega

end ReturnLaw
