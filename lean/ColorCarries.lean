import ColorGoodstein

/-! Carrying cannot decrease the value after a strict base increase.
In particular, different summands can pay for different parts of the descent. -/
namespace TreeColors
noncomputable section
namespace Radix

variable {b c : Nat}

theorem onPower (h : 2 ≤ b) (c e : Nat) :
    change b c (b^e) = c^(change b c e) := by
  have u := evaluate h c e 0 (by
    rw [Nat.add_zero]; exact Nat.pow_lt_pow_right h (Nat.lt_succ_self _))
  rw [Nat.add_zero,changeZero h,Nat.add_zero] at u
  exact u

theorem below (h : 2 ≤ b) (l : b ≤ c) {n k} (s : n < b^(k+1)) :
    change b c n < b*c^(change b c k) := by
  apply (raise h l _ (note h n).1).band _ (note h k).1 _ (Nat.le_refl _)
  rw [(note h n).2,(note h k).2,Nat.mul_comm,← Nat.pow_succ]
  exact s

theorem insertPower (h : 2 ≤ b) (l : b < c) (x e : Nat) :
    change b c x + c^(change b c e) ≤ change b c (x + b^e) := by
  have o := Nat.le_of_lt l
  have m := mono h o
  have pos : 0 < c := by omega
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases t : x < b^e
    · have u : b^e + x < b^(e+1) := by
        have a := Nat.mul_le_mul_left (b^e) h
        rw [Nat.pow_succ]
        omega
      rw [Nat.add_comm x,evaluate h _ _ _ u,Nat.add_comm]
      exact Nat.le_refl _
    obtain ⟨k,p,w⟩ := power h x (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < b))
      (Nat.le_of_not_lt t))
    have le : e ≤ k :=
      Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right h).mp
        (Nat.lt_of_le_of_lt (Nat.le_of_not_lt t) w))
    by_cases v : x + b^e < b^(k+1)
    · have y := above h k
      let r := x-b^k
      have a : b^k + r = x := Nat.add_sub_of_le p
      have d := ih r (by unfold r; omega)
      have z := evaluate h c k (r+b^e) (by rw [← Nat.add_assoc,a]; exact v)
      rw [← Nat.add_assoc,a] at z
      have q := evaluate h c k r (by rw [a]; exact w)
      rw [a] at q
      rw [q,z,Nat.add_assoc]
      exact Nat.add_le_add_left d _
    have a := below h o w
    have d : c^(change b c e) ≤ c^(change b c k) :=
      Nat.pow_le_pow_right pos (Ramsey.weak m le)
    have j : (b+1)*c^(change b c k) ≤ c^(change b c (k+1)) := by
      have f := Nat.mul_le_mul_right (c^(change b c k)) l
      apply Nat.le_trans f
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right pos (m (Nat.lt_succ_self _))
    rw [Nat.succ_mul] at j
    have g := Ramsey.weak m (Nat.le_of_not_lt v)
    rw [onPower h] at g
    omega

theorem superadd (h : 2 ≤ b) (l : b < c) (x y : Nat) :
    change b c x + change b c y ≤ change b c (x+y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases a : y = 0
    · rw [a,changeZero h,Nat.add_zero,Nat.add_zero]; exact Nat.le_refl _
    obtain ⟨k,p,w⟩ := power h y (by omega)
    have t := above h k
    let r := y - b^k
    have g : b^k + r = y := Nat.add_sub_of_le p
    have o := evaluate h c k r (by rw [g]; exact w)
    rw [g] at o
    have d := insertPower h l (x+r) k
    rw [Nat.add_assoc,Nat.add_comm r,g] at d
    have s := ih r (by unfold r; omega)
    omega

theorem many (h : 2 ≤ b) (l : b < c) (m y : Nat) :
    m * change b c y ≤ change b c (m*y) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (superadd h l _ _)

theorem onBase (h : 2 ≤ b) (c) : change b c b = c := by
  have z : change b c 1 = 1 := by
    have := onPower h c 0
    rwa [Nat.pow_zero,changeZero h,Nat.pow_zero] at this
  have a := onPower h c 1
  rwa [Nat.pow_one,z,Nat.pow_one] at a

end Radix

end
end TreeColors
