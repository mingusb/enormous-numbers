import ColorDiagonal

/-!
# A ladder of function types

At level zero the inputs are growth functions. Each new level consists of
functions from the preceding level to itself. The height is a value supplied
by the preceding entry. Application down the ladder composes the entire
diagonal operator a tower-sized number of times.
-/

namespace TreeColors
noncomputable section

/-- The type changes at every step. All of these types live in Type 0. -/
def Level : Nat → Type
  | 0 => Rate
  | k+1 => Level k → Level k

def church (k a : Nat) : Level (k+2) :=
  fun (f : Level k → Level k) => repeatOp f a

def descendTypes (a : Nat) : (k : Nat) → Level (k+2) → Level 2
  | 0,x => x
  | k+1,x => descendTypes a k (x (church k a))

def controller (a : Nat) : Operator → Operator :=
  descendTypes a a (church a a)

/-- The previous score controls both the number of types and the
number of repetitions at each type. -/
def amplify (f : Rate) (n : Nat) := controller (f n) diagonal f n

def thirdEntry := amplify (diagonal mask) (2^512)

/-- An ordinary arithmetic description of the iteration count.
At height zero the tower already has one copy of the base. -/
def stack (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => a^(stack a n)

theorem repeatAdd {α : Type} (f : α → α) (i j : Nat) (x : α) :
    repeatOp f (i+j) x = repeatOp f j (repeatOp f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,repeatOp,ih,repeatOp]

theorem repeatMul {α : Type} (f : α → α) (a b : Nat) :
    repeatOp (repeatOp f a) b = repeatOp f (a*b) := by
  funext x
  induction b with
  | zero => rfl
  | succ b ih => rw [repeatOp,ih,Nat.mul_succ,repeatAdd]

theorem applyChurch (k a b : Nat) :
    (church (k+1) b) (church k a) = church k (a^b) := by
  change repeatOp (church k a) b = church k (a^b)
  induction b with
  | zero => rw [Nat.pow_zero];rfl
  | succ b ih =>
    funext f
    change repeatOp ((repeatOp (church k a) b) f) a = repeatOp f (a^(b+1))
    rw [ih,Nat.pow_succ]
    exact repeatMul f (a^b) a

def stackFrom (a b : Nat) : Nat → Nat
  | 0 => b
  | k+1 => stackFrom a (a^b) k

theorem descendCount (a k b : Nat) :
    descendTypes a k (church k b) = church 0 (stackFrom a b k) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [descendTypes,applyChurch,stackFrom]
    exact ih _

theorem stackFromStep (a b k : Nat) :
    stackFrom a b (k+1) = a^(stackFrom a b k) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact ih (a^b)

theorem sameStack (a k : Nat) : stackFrom a a k = stack a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stackFromStep,ih,stack]

theorem controllerCount (a : Nat) (T : Operator) :
    controller a T = repeatOp T (stack a a) := by
  unfold controller
  rw [descendCount,sameStack]
  rfl

theorem stackBase {a : Nat} (h : 0 < a) (k : Nat) : a ≤ stack a k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [stack]
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one a).symm)
      (Nat.pow_le_pow_right h (show 1 ≤ stack a k from Nat.lt_of_lt_of_le h ih))

theorem diagonalImproves : Improves diagonal := fun _ h n => growsAgain h n

theorem amplifyCount (f : Rate) (n : Nat) :
    amplify f n = repeatOp diagonal (stack (f n) (f n)) f n := by
  rw [amplify,controllerCount]

/-- A single uniform inequality covers all counts below the tower. -/
theorem beyondRepeats {f : Rate} (h : Grows f) {n k : Nat}
    (l : k < stack (f n) (f n)) :
    repeatOp diagonal k f n < amplify f n := by
  rw [amplifyCount]
  have step : repeatOp diagonal k f n < repeatOp diagonal (k+1) f n :=
    growsAgain (retained diagonalImproves h k) n
  exact Nat.lt_of_lt_of_le step (climb diagonalImproves h n l)

theorem anyFixedCount {f : Rate} (h : Grows f) {n k : Nat} (l : k ≤ n) :
    repeatOp diagonal k f n < amplify f n :=
  beyondRepeats h (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt l (rises h n))
    (stackBase (Nat.lt_of_le_of_lt (Nat.zero_le _) (rises h n)) _))

theorem amplifyImproves : Improves amplify :=
  fun _ h n => anyFixedCount h (Nat.zero_le n)

theorem secondGrowth : Grows (diagonal mask) :=
  fun n => Nat.le_trans (maskGrowth n) (Nat.le_of_lt (growsAgain maskGrowth n))

set_option exponentiation.threshold 600 in
theorem thirdWins : secondEntry < thirdEntry :=
  amplifyImproves _ secondGrowth (2^512)

theorem thirdCountAt (n : Nat) :
    let m := diagonal mask n
    amplify (diagonal mask) n = repeatOp diagonal (stack m m) (diagonal mask) n :=
  amplifyCount (diagonal mask) n

set_option exponentiation.threshold 600 in
theorem thirdCount :
    thirdEntry = repeatOp diagonal (stack secondEntry secondEntry) (diagonal mask) (2^512) :=
  thirdCountAt (2^512)

end
end TreeColors
