import ClockArithmetic
import ColorReturnLaw
import ReturnExact

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

attribute [local irreducible] TreeColors.hundredSeventhEntry first survey rerun

theorem dominates (b : Nat) :
    ∃ x, HasClock x (layers b+200000) ∧ rerun b < x := by
  obtain ⟨k,hk,big⟩ := anyWidth b
  have c := callTwo (represent hasCeilingN) (clockTwo (numeral b)) hk
  have small : b < layers b :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨cap (2^b) k,c.up (by omega),by unfold rerun; exact capBound big⟩

theorem costAt {x : Nat} {ns : List Nat} (h : x ∈ ns) : x ≤ cost ns := by
  have u := Dovetail.Code.paid (List.mem_map_of_mem
    (f:=fun n => 2*n-ones n) h)
  exact Nat.le_trans (by have := digitLimit x; omega : x ≤ 2*x-ones x) u

theorem priceAt {h n m : Nat} (hn : HasClock n m) (hm : m ≤ h) :
    2^n ≤ survey h := by
  unfold survey
  rw [optimum]
  exact Nat.pow_le_pow_right (by decide) (costAt (hn.clock hm))

theorem priceStrict {h n m : Nat} (hn : HasClock n m) (hm : m ≤ h) :
    n < survey h :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (priceAt hn hm)

theorem dominatesAt (b h : Nat) (e : layers b + 200006 ≤ h) :
    2^(2^(2^(rerun b))) ≤ survey h := by
  obtain ⟨x,hx,lt⟩ := dominates b
  have lo := priceAt (h:=h) (clockTwo (clockTwo hx)) (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)))) lo

theorem firstCapacity : layers level + 200006 ≤ 2^64 := by decide

theorem firstBound : 2^(2^(2^TreeColors.hundredSixthEntry)) ≤ first := by
  have u := dominatesAt level (2^64) firstCapacity
  rw [sameRun] at u
  unfold first
  exact u

end
end ReturnLaw.Transfer
