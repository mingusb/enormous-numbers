import DovetailDigits
import DovetailTurn

namespace Dovetail

/-! Compare admissions at two rounds. Shift every state count q to
q+h, leaving the input length fixed. Each of the h new states has two
instructions. Each has at least 4h+1 choices, independent of q. -/

def copies (h : Nat) := ((h*4+1)*(h*4+1))^h

theorem jobShift (n q h : Nat) :
    jobs n q * copies h ≤ jobs (n+h) (q+h) := by
  unfold jobs copies
  rw [Nat.add_sub_add_right,Nat.mul_right_comm,Nat.pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _

theorem beforeStep (n q : Nat) : before n (q+1) = before n q + jobs n q := by
  rw [before,before,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
    List.sum_singleton]

theorem beforeShift (n q h : Nat) :
    before n q * copies h ≤ before (n+h) (q+h) := by
  induction q with
  | zero => rw [show before n 0 = 0 by rfl,Nat.zero_mul];exact Nat.zero_le _
  | succ q ih =>
    rw [beforeStep,Nat.add_mul,show q+1+h = q+h+1 by omega,beforeStep]
    exact Nat.add_le_add ih (jobShift _ _ _)

theorem rosterShift (w h : Nat) :
    admitted w * copies h ≤ admitted (w+h) := by
  induction w with
  | zero => rw [admitted,Nat.zero_mul]; exact Nat.zero_le _
  | succ w ih =>
    rw [admitted,Nat.add_mul,show w+1+h = w+h+1 by omega,admitted]
    apply Nat.add_le_add ih
    rw [show w+h+1 = w+1+h by omega]
    exact beforeShift _ _ _

theorem manyCopies {w f : Nat} (d : 4 ≤ w) (h : 2*w ≤ f) :
    (admitted w * f^f)*16 ≤ admitted f := by
  let k := f-w
  have e : w + k = f := by omega
  have b : 16 * f^f ≤ copies k := by
    calc
      16 * f^f ≤ 2^f * f^f :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 2 > 0) (show 4 ≤ f by omega))
      _ = (2*f)^f := (Nat.mul_pow _ _ _).symm
      _ ≤ (k*4+1)^f := Nat.pow_le_pow_left (by omega) _
      _ ≤ (k*4+1)^(k+k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = copies k := by rw [copies,Nat.pow_add,Nat.mul_pow]
  rw [Nat.mul_assoc,Nat.mul_comm (f^f)]
  have u := rosterShift w k
  rw [e] at u
  exact Nat.le_trans (Nat.mul_le_mul_left _ b) u

end Dovetail
