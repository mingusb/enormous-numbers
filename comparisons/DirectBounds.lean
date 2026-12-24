import EveryRecord
import GardenNumber
namespace DirectBounds
open BoardTransfer.Frame BlogExample TreeColors TreeColors.StrictOrder
set_option exponentiation.threshold 600

theorem bb100 : entry > BB 100 := bb_stable.beaten 100 (by decide +kernel)

theorem allSixteen (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 16) :
    let x := values[90+i]'(by rw [count]; omega)
    x > BB 100 ∧ x > BBB 1000 ∧ x > nestedBB 100 ∧ x > GardenNumber.number := by
  have lt : entry < values[90+i]'(by rw [count]; omega) :=
    (allPairs (i:=0) (j:=90+i) (by rw [count]; decide)
      (by rw [count]; omega) (by omega)).1
  exact ⟨Nat.lt_trans bb100 lt, Nat.lt_trans beeping1000 lt,
    Nat.lt_trans ordinary100 lt, GardenNumber.allSixteen i lo hi⟩

/-- The two direct comparisons used in the paper. -/
theorem beavers (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 16) :
    let x := values[90+i]'(by rw [count]; omega)
    x > BB 100 ∧ x > BBB 1000 := by
  exact And.intro (allSixteen i lo hi).1 (allSixteen i lo hi).2.1

#print axioms beavers
#print axioms bb100
#print axioms allSixteen
end DirectBounds
