import BinderyPlan

namespace Bindery
open Classical
noncomputable section

/-- Every depth d supplies a lower bound, even for an unbalanced tree. -/
theorem line (t : Plan) (d : Nat) : (d+1)*files t ≤ copies t + 2^d := by
  induction t generalizing d with
  | single =>
    simp only [files,copies,Nat.mul_one,Nat.zero_add]
    exact Nat.lt_two_pow_self
  | fuse l r a b =>
    rw [files,copies]
    cases d with
    | zero => simp; omega
    | succ d =>
      have x := a d
      have y := b d
      rw [Nat.succ_mul,Nat.mul_add,Nat.pow_succ]
      omega

/-- Every point between adjacent powers of two lies on the line. -/
theorem onLine (d : Nat) {n : Nat} (a : 2^d ≤ n) (b : n ≤ 2^(d+1)) :
    ∃ t, files t = n ∧ copies t + 2^(d+1) = (d+2)*n := by
  induction d generalizing n with
  | zero =>
    change 1 ≤ n at a
    change n ≤ 2 at b
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact ⟨.single,rfl,rfl⟩
    exact ⟨.fuse .single .single,rfl,rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at b
    rw [Nat.pow_succ] at a b
    let k := min (2^(d+1)) (n-2^d)
    have u : k = min (2^d * 2) (n-2^d) := by rw [← Nat.pow_succ]
    obtain ⟨l,h,p⟩ := ih (n:=k) (by omega) (by rw [Nat.pow_succ]; omega)
    obtain ⟨r,g,q⟩ := ih (n:=n-k) (by omega) (by rw [Nat.pow_succ]; omega)
    have m : k+(n-k) = n := by omega
    refine ⟨.fuse l r,by rw [files,h,g,m],?_⟩
    rw [copies,h,g,m,Nat.pow_succ,Nat.succ_mul]
    have e := Nat.mul_add (d+2) k (n-k)
    rw [m] at e
    omega

end
end Bindery
