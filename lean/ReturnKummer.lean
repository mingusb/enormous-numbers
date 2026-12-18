import ReturnCenter
import ReturnDigits

namespace ReturnLaw

def Sharp (e x : Nat) : Prop := ∃ a : Nat, x = 2^e * (2*a+1)

theorem Sharp.dvd {e x : Nat} (h : Sharp e x) : 2^e ∣ x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨_, ha⟩

theorem Sharp.mul {e f x y : Nat} (hx : Sharp e x) (hy : Sharp f y) :
    Sharp (e+f) (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨a*(2*b+1)+b, ?_⟩
  rw [Nat.pow_add, Nat.mul_mul_mul_comm (2^e), Nat.add_mul (2*a),
    Nat.one_mul, Nat.mul_assoc 2 a]
  congr 1
  omega

theorem stripOdds (k a x : Nat) (h : 2^k ∣ (2*a+1)*x) : 2^k ∣ x := by
  induction k generalizing x with
  | zero => exact Nat.one_dvd x
  | succ k ih =>
    have he : 2 ∣ (2*a+1)*x := Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : 1 ≤ k+1)) h
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at he
    have : 2 ∣ x := by omega
    obtain ⟨t,rfl⟩ := this
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_left_comm] at h
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_dvd_mul_left 2 (ih t (Nat.dvd_of_mul_dvd_mul_left (by decide) h))

theorem Sharp.pull {e f x y : Nat} (h : Sharp (e+f) (x*y)) (hx : Sharp e x) : Sharp f y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,hb⟩ := h
  rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc] at hb
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hb
  obtain ⟨t,rfl⟩ := stripOdds f a y ⟨_,eq⟩
  rw [Nat.mul_left_comm] at eq
  have ho := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at ho
  exact ⟨t/2, by rw [show 2*(t/2)+1 = t by omega]⟩

theorem exactCenter (n : Nat) : Sharp (ones n) (central n) := by
  induction n with
  | zero => rw [onesZero]; exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,a,ha,hk⟩ := carry n
    refine Sharp.pull (e := k) (x := n+1) ?_ ⟨a,ha⟩
    rw [centralStep, Nat.add_comm k, ← hk, Nat.add_comm (ones n)]
    have h : Sharp 1 2 := ⟨0,rfl⟩
    have o : Sharp 0 (2*n+1) := ⟨n,by simp⟩
    exact h.mul (by simpa using o.mul ih)

end ReturnLaw
