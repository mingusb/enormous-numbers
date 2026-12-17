import ColorDiagonal

/- The comparison scale is defined only here. Neither entry imports it. -/
namespace TreeColors
noncomputable section

/-- Zero arrows is multiplication. One is exponentiation, two give
power towers, and the next operation repeats the preceding one. -/
def arrows (a : Nat) : Nat → Rate
  | 0 => fun x => a*x
  | r+1 => fun x => repeatOp (arrows a r) x 1

theorem squareBound (n : Nat) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction h with
  | refl => decide
  | @step n l ih =>
    have w : 4*n ≤ n*n := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    change 4 ≤ n at l
    omega

theorem compareRepeats {p q : Rate} {a : Nat} (h : Grows q)
    (dom : ∀ x y, x ≤ y → a ≤ y → p x ≤ q y)
    {v w : Nat} (vw : v ≤ w) (ay : a ≤ w) (k : Nat) :
    repeatOp p k v ≤ repeatOp q k w := by
  induction k with
  | zero => exact vw
  | succ k ih =>
    have yw : w ≤ repeatOp q k w := longer h w (Nat.zero_le _)
    exact dom _ _ ih (Nat.le_trans ay yw)

theorem scaleBound {f : Rate} (h : Grows f) {a : Nat} (ha : 4 ≤ a) (r : Nat) :
    ∀ x y, x ≤ y → a ≤ y → arrows a r x ≤ repeatOp promote r f y := by
  induction r with
  | zero =>
    intro x y l w
    exact Nat.le_trans (Nat.mul_le_mul w l)
      (Nat.le_trans (squareBound y (Nat.le_trans ha w)) (h y))
  | succ r ih =>
    intro x y l w
    have g := retained promotion h r
    have h1 := compareRepeats g ih (show 1 ≤ y by omega) w x
    exact Nat.le_trans h1 (longer g y (show x ≤ y+2 by omega))

/-- Use just the first two jumps to certify a lower bound. -/
theorem diagonalScale {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    arrows (f n) (f n) (f n) < diagonal f n := by
  let g := repeatOp promote (f n) f
  have n1 : f n < g n :=
    Nat.lt_of_lt_of_le (promotion f h n) (climb promotion h n (show 1 ≤ f n by omega))
  have s1 : arrows (f n) (f n) (f n) ≤ stage 1 f n :=
    scaleBound h a (f n) (f n) (g n) (Nat.le_of_lt n1) (Nat.le_of_lt n1)
  have s2 : stage 1 f n < stage 2 f n :=
    overtake (everyStage 1) h (show 1 ≤ f n by omega)
  exact Nat.lt_of_le_of_lt s1 (Nat.lt_of_lt_of_le s2
    (stageOrder h n (show 2 ≤ f n by omega)))

theorem atSize (n : Nat) (l : 4 ≤ n) :
    arrows (mask n) (mask n) (mask n) < diagonal mask n :=
  diagonalScale maskGrowth n (Nat.le_trans l (Nat.le_of_lt (rises maskGrowth n)))

set_option exponentiation.threshold 600 in
theorem arrowComparison : arrows entry entry entry < secondEntry :=
  atSize (2^512) (by decide +kernel)

def tower (height : Nat) := repeatOp (fun x => 2^x) height 1

theorem towerScale {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    tower (f n) < diagonal f n := by
  let g := repeatOp promote (f n) f
  have n1 : f n < g n :=
    Nat.lt_of_lt_of_le (promotion f h n) (climb promotion h n (show 1 ≤ f n by omega))
  have p : 1 ≤ g n := Nat.le_trans (show 1 ≤ f n by omega) (Nat.le_of_lt n1)
  have h0 : tower (f n) ≤ repeatOp f (f n) (g n) :=
    compareRepeats (a:=0) h (fun x y l _ => Nat.le_trans
      (Nat.pow_le_pow_right (by decide) l) (h y)) p (Nat.zero_le _) _
  have h1 : tower (f n) ≤ promote f (g n) :=
    Nat.le_trans h0 (longer h (g n) (show f n ≤ g n+2 by omega))
  have h2 : tower (f n) ≤ stage 1 f n :=
    Nat.le_trans h1 (climb promotion h (g n) (show 1 ≤ f n by omega))
  have h3 : stage 1 f n < stage 2 f n :=
    overtake (everyStage 1) h (show 1 ≤ f n by omega)
  exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h3
    (stageOrder h n (show 2 ≤ f n by omega)))

theorem towerAtSize (n : Nat) (l : 4 ≤ n) :
    tower (mask n) < diagonal mask n :=
  towerScale maskGrowth n (Nat.le_trans l (Nat.le_of_lt (rises maskGrowth n)))

set_option exponentiation.threshold 600 in
theorem towerComparison : tower entry < secondEntry :=
  towerAtSize (2^512) (by decide +kernel)

example : arrows 2 1 4 = 16 := by decide
example : arrows 2 2 3 = 16 := by decide
example : arrows 2 3 3 = 65536 := by decide +kernel
example : tower 4 = 65536 := by decide

end
end TreeColors
