import ColorTypes
import ColorScale

namespace TreeColors
noncomputable section

theorem amplifyScale {f : Rate} (h : Grows f) (n : Nat) (l : 4 ≤ n) :
    arrows (f n) (f n) (f n) < amplify f n := by
  have low := diagonalScale h n (Nat.le_trans l (Nat.le_of_lt (rises h n)))
  have high : diagonal f n < amplify f n := anyFixedCount h (show 1 ≤ n by omega)
  exact Nat.lt_trans low high

set_option exponentiation.threshold 600 in
theorem thirdScale : arrows secondEntry secondEntry secondEntry < thirdEntry :=
  amplifyScale secondGrowth (2^512) (by decide +kernel)

example : stack 2 2 = 16 := by decide
example : stack 2 3 = 65536 := by decide
example : stack 3 1 = 27 := by decide

end
end TreeColors
