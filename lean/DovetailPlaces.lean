import DovetailShift

namespace Dovetail

/-! Count places in base ten. The rightmost column in a history is a
bit. The places counted here are instead the first decimal digits of
a fraction of the whole integer. -/

noncomputable def places (w : Nat) : Nat :=
  admitted w * (finish w)^(finish w)

theorem placesCount {w : Nat} (d : 4 ≤ w) :
    w ≤ places w ∧ places w * 16 ≤ (trace (finish w)).length := by
  have h := twice d
  constructor
  · have cap := rosterBound w
    rw [admittedCount] at cap
    have low : w ≤ admitted w := by have := Nat.lt_two_pow_self (n:=w); omega
    calc
      w ≤ admitted w := low
      _ = admitted w * 1 := (Nat.mul_one _).symm
      _ ≤ places w := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  · apply Nat.le_trans (manyCopies d h)
    generalize finish w = r at *
    cases r with
    | zero => omega
    | succ r =>
      rw [trace,List.length_append,roundSize,admittedCount]
      exact Nat.le_add_right _ _

theorem decimalRoom {b k z : Nat} (p : 0 < k) (g : b ≤ k)
    (room : 2^(k*16-1) ≤ z) : b * 10^k < z := by
  have bnd : b < 2^k := Nat.lt_of_le_of_lt g Nat.lt_two_pow_self
  calc
    b * 10^k < 2^k * 10^k := Nat.mul_lt_mul_of_pos_right bnd (Nat.pow_pos (by decide))
    _ ≤ 2^k * (2^4)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(k+4*k) := by rw [Nat.pow_add,Nat.pow_mul]
    _ ≤ 2^(k*16-1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ z := room

/-- The first P·F^F decimal places of b/record w all vanish whenever
b is at most the protected width. P counts protected machine-input
pairs, and F is the settling round. -/
theorem leadingPlaces {w b : Nat} (d : 4 ≤ w) (g : b ≤ w)
    {i : Nat} (u : i ≤ places w) :
    b * 10^i < record w ∧ b * 10^i / record w = 0 := by
  obtain ⟨a,c⟩ := placesCount d
  have f : 0 < finish w := Nat.lt_of_lt_of_le (by omega) (width_le w)
  have bound : 2^((trace (finish w)).length-1) ≤ record w := by
    unfold record
    generalize finish w = r at *
    cases r with
    | zero => omega
    | succ t => exact (bitLength t).1
  have e := decimalRoom (by omega : 0 < places w) (Nat.le_trans g a)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.sub_le_sub_right c 1)) bound)
  have v := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (by decide : 10 > 0) u)) e
  exact ⟨v,Nat.div_eq_of_lt v⟩

end Dovetail
