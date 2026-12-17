import ColorParty

/-! A common scale for the plot. One unit takes x to x with x−2
arrows applied to x. These definitions only measure the records. -/
namespace TreeColors
noncomputable section
namespace PlotScale

def unit (x : Nat) := arrows x (x-2) x

/-- Arrow functions grow strictly in the right argument, and for
positive inputs their values exceed their arguments. -/
theorem vertical {a : Nat} (h : 2 ≤ a) (k : Nat) :
    Increases (arrows a k) ∧ ∀ x, 1 ≤ x → x < arrows a k x := by
  induction k with
  | zero =>
    constructor
    · intro i j l
      exact Nat.mul_lt_mul_of_pos_left l (by omega : 0 < a)
    intro x p
    change x < a*x
    have t := Nat.mul_le_mul_right x h
    omega
  | succ k ih =>
    have up (i : Nat) : i < repeatOp (arrows a k) i 1 := by
      induction i with
      | zero => exact Nat.lt_succ_self _
      | succ i u => exact Nat.lt_of_le_of_lt u (ih.2 _ (by omega))
    exact ⟨increasesOfStep (fun i => ih.2 _ (Nat.lt_of_le_of_lt
        (Nat.zero_le i) (up i))),fun x _ => up x⟩

theorem level {a x : Nat} (h : 2 ≤ a) (k : Nat) :
    arrows a k x ≤ arrows a (k+1) x := by
  cases x with
  | zero =>
    cases k with
    | zero => exact (show a*0 ≤ 1 by rw [Nat.mul_zero];omega)
    | succ => exact Nat.le_refl _
  | succ x =>
    have p : x+1 ≤ arrows a (k+1) x := by
      cases x with
      | zero => exact Nat.le_refl _
      | succ x => exact (vertical h (k+1)).2 _ (Nat.succ_pos _)
    exact Ramsey.weak (vertical h k).1 p


theorem bases {a b : Nat} (h : 2 ≤ a) (l : a ≤ b) (k : Nat) :
    ∀ x y, x ≤ y → arrows a k x ≤ arrows b k y := by
  induction k with
  | zero => exact fun _ _ u => Nat.mul_le_mul l u
  | succ k ih =>
    intro x y u
    have step (j : Nat) : arrows a (k+1) j ≤ arrows b (k+1) j := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j s => exact ih _ _ s
    exact Nat.le_trans (step x) (Ramsey.weak (vertical (Nat.le_trans h l) (k+1)).1 u)

theorem levels {a i j : Nat} (h : 2 ≤ a) (l : i ≤ j) (x : Nat) :
    arrows a i x ≤ arrows a j x := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (level h _)

theorem rise {x} (h : 4 ≤ x) : x < unit x :=
  (vertical (by omega : 2 ≤ x) (x-2)).2 _ (by omega)

theorem monotone {x y} (h : 4 ≤ x) (l : x ≤ y) : unit x ≤ unit y :=
  Nat.le_trans (bases (by omega : 2 ≤ x) l (x-2) _ _ l)
    (levels (by omega : 2 ≤ y) (by omega : x-2 ≤ y-2) y)

theorem iterBound {x} (h : 4 ≤ x) (i : Nat) : 4 ≤ repeatOp unit i x := by
  induction i with
  | zero => exact h
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (rise ih))

theorem atLeast {T : Operator} {f : Rate} (s : Improves T) (g : Grows f)
    (n : Nat) (m : 4 ≤ f n)
    (step : ∀ a, Grows a → 4 ≤ a n → unit (a n) < T a n) (i : Nat) :
    repeatOp unit (i+1) (f n) < repeatOp T (i+1) f n := by
  induction i with
  | zero => exact step f g m
  | succ i ih =>
    have b := iterBound m (i+1)
    exact Nat.lt_of_le_of_lt (monotone b (Nat.le_of_lt ih))
      (step _ (retained s g _) (Nat.le_trans b (Nat.le_of_lt ih)))

theorem iterPositive {T : Operator} {f : Rate} (s : Improves T) (g : Grows f)
    (n : Nat) (m : 4 ≤ f n)
    (step : ∀ a, Grows a → 4 ≤ a n → unit (a n) < T a n)
    {i : Nat} (p : 0 < i) : repeatOp unit i (f n) < repeatOp T i f n := by
  cases i with
  | zero => omega
  | succ k => exact atLeast s g n m step k

theorem secondStage (n : Nat) (f : Rate) (h : Grows f) (a : 4 ≤ f n) :
    unit (f n) < stage 2 f n := by
  let g := repeatOp promote (f n) f
  have p : f n < g n :=
    Nat.lt_of_lt_of_le (promotion f h n) (climb promotion h n (show 1 ≤ f n by omega))
  have b : arrows (f n) (f n) (f n) ≤ stage 1 f n :=
    scaleBound h a (f n) (f n) (g n) (Nat.le_of_lt p) (Nat.le_of_lt p)
  have u : unit (f n) ≤ arrows (f n) (f n) (f n) :=
    levels (by omega : 2 ≤ f n) (Nat.sub_le _ _) _
  exact Nat.lt_of_le_of_lt (Nat.le_trans u b)
    (overtake (everyStage 1) h (show 1 ≤ f n by omega))

theorem manyDiagonal {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    repeatOp unit (f n) (f n) < diagonal f n := by
  have s := iterPositive (everyStage 2) h n a (secondStage n) (show 0 < f n by omega)
  have l : repeatOp (stage 2) (f n) f n < stage 3 f n :=
    overtake (everyStage 2) h (Nat.le_refl (f n))
  exact Nat.lt_of_lt_of_le (Nat.lt_trans s l) (stageOrder h n (by omega : 3 ≤ f n))

theorem manyTypes {f : Rate} (h : Grows f) (n : Nat) (a : 4 ≤ f n) :
    repeatOp unit (stack (f n) (f n)) (f n) < amplify f n := by
  have s (g : Rate) (b : Grows g) (l : 4 ≤ g n) : unit (g n) < diagonal g n :=
    Nat.lt_of_lt_of_le (secondStage n g b l) (stageOrder b n (by omega : 2 ≤ g n))
  rw [amplifyCount]
  exact iterPositive diagonalImproves h n a s (Nat.lt_of_lt_of_le
    (by omega : 0 < f n) (stackBase (by omega) _))

set_option exponentiation.threshold 600 in
theorem firstLarge : 4 ≤ entry :=
  Nat.le_trans (by decide +kernel : 4 ≤ 2^512) (Nat.le_of_lt (rises maskGrowth _))

set_option exponentiation.threshold 600 in
theorem secondJump : repeatOp unit entry entry < secondEntry :=
  manyDiagonal maskGrowth (2^512) firstLarge

set_option exponentiation.threshold 600 in
theorem thirdJump : repeatOp unit (stack secondEntry secondEntry) secondEntry < thirdEntry :=
  manyTypes secondGrowth (2^512) (Nat.le_trans firstLarge (Nat.le_of_lt secondWins))

theorem wordsGrow {n : Nat} (a : 4 ≤ n) : unit n < Words.run n :=
  Nat.lt_trans (Vectors.above _ a)
    (Words.extendsVector (by omega : 0 < n) (Nat.le_refl _))

theorem nextBank (f : Rate) (i n : Nat) :
    bank f (i+1) n = bank f i n + f (bank f i n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => exact ih _

theorem manyBlocks {f : Rate} (g : ∀ x, 4 ≤ x → unit x < f x)
    {n : Nat} (h : 4 ≤ n) {i : Nat} (a : 0 < i) :
    repeatOp unit i n < bank f i n - n := by
  have b (j : Nat) : repeatOp unit j n ≤ bank f j n := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [nextBank,repeatOp]
      have w := iterBound h j
      exact Nat.le_trans (monotone w ih) (Nat.le_trans (Nat.le_of_lt
        (g _ (Nat.le_trans w ih))) (Nat.le_add_left ..))
  cases i with
  | zero => omega
  | succ i =>
    rw [nextBank,repeatOp]
    have e := Nat.lt_of_le_of_lt (monotone (iterBound h i) (b i))
      (g _ (Nat.le_trans h (bankBase f i n)))
    have u := bankBase f i n
    omega

theorem fourthJump : unit thirdEntry < fourthEntry := fourthScale

theorem fifthJump : unit fourthEntry < fifthEntry := wordsGrow fourthLarge

theorem sixthJump : repeatOp unit fifthEntry fifthEntry < sixthEntry :=
  Nat.lt_of_lt_of_le (manyBlocks (fun _ h => wordsGrow h) fifthLarge
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) fifthLarge))
    (Garden.packedBound (Nat.le_trans (by decide : 3 ≤ 4) fifthLarge))

theorem seventhJump : unit sixthEntry < seventhEntry := seventhScale

end PlotScale

end
end TreeColors
