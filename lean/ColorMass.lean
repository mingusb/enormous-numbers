import ColorLot

/-! The upper estimate uses complete coverage. The lower estimate
uses a single rare distinguishing event. No floating point arithmetic. -/
namespace TreeColors
open Classical
noncomputable section
namespace Lot


theorem half {A : Type} (D : List A) (p : 0 < D.length) {P}
    (e : ∀ l, P l → Incomplete D l) :
    let t := 2*D.length*D.length
    2*mass D t P ≤ D.length^t := by
  let N := D.length
  let t := 2*N*N
  have w := Nat.le_trans (mono e t) (missed D t)
  have g : (N+t)*(N-1)^t ≤ N*N^t := by
    have a := decay (N-1) t
    rwa [Nat.sub_add_cancel (show 1 ≤ N from p)] at a
  have r : t*(N-1)^t ≤ N*N^t :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) g
  have v : N*(2*(N*(N-1)^t)) = t*(N-1)^t := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm N 2]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 w)
  apply Nat.le_of_mul_le_mul_left _ p
  exact Nat.le_trans (Nat.le_of_eq v) r

theorem hits {y z N : Nat} (h : y+z = N) (t : Nat) :
    N*N^t ≤ N*y^t + t*z*N^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := Nat.mul_le_mul_right N ih
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc N (y^t),Nat.mul_assoc (t*z)] at a
    have d := Nat.mul_le_mul_left N
      (Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by omega : y ≤ N) t))
    have m : N*(N^t*z) = z*(N^t*N) := by
      rw [Nat.mul_comm _ z,Nat.mul_left_comm,Nat.mul_comm N (N^t)]
    rw [m] at d
    have b : N*(y^t*N) = N*(y^t*y)+N*(y^t*z) := by
      rw [← h,Nat.mul_add,Nat.mul_add]
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,Nat.add_mul]
    omega

theorem required {a z N t : Nat} (p : 0 < N) (e : a+z = N) (u : 2*a^t ≤ N^t) :
    N ≤ 2*t*z := by
  have w := hits e t
  have v := Nat.mul_le_mul_left N u
  rw [← Nat.mul_assoc,Nat.mul_comm N 2,Nat.mul_assoc] at v
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos p (n:=t))
  rw [Nat.mul_assoc 2 t,Nat.mul_assoc 2]
  omega

end Lot

end
end TreeColors
