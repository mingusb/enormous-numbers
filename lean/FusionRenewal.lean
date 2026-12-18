import FusionMargins

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open TreeColors Canopy.Witness
attribute [local irreducible] hundredFourthEntry hundredFifthEntry
  returns reserve fuel Witness.K core

variable {m n j k x y : Nat} {f g : Scale}

theorem reinvestGrowth {b : Scale} (h : Growing b) : Growing (reinvest b) := by
  unfold reinvest
  have q := invest_grows h (core b)
  exact ⟨fun i => Nat.lt_trans (q.tall i) ((raisedIncome q).tall _),
    fun e => (raisedIncome q).order (q.order e)⟩

theorem restarted (i : Nat) : Growing (repeatOp reinvest i fuel) := by
  induction i with
  | zero => exact running
  | succ i h => rw [repeatOp];exact reinvestGrowth h

theorem reproduces : reinvest fuel 0 = hundredFourthEntry := by
  unfold hundredFourthEntry reinvest Canopy.value reserve
  rfl

def Grows (f : Scale) := ∀ n, hundredFourthEntry ≤ n → n < f n
def Beats (f g : Scale) :=
  ∀ n m, hundredFourthEntry ≤ n → n ≤ m → f n < g m

theorem twoBelow (e : hundredFourthEntry ≤ n) : 2 ≤ n :=
  Nat.le_trans (Nat.le_trans (by decide) hundredFourthLarge) e

theorem kGrows : Grows K := fun _ e => K_inflates (twoBelow e)

theorem moreSteps (h : Grows f) (a : hundredFourthEntry ≤ n) (e : j ≤ k) :
    repeatOp f j n ≤ repeatOp f k n := by
  have w (d) : n ≤ repeatOp f d n := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [repeatOp]
      exact Nat.le_trans ih (Nat.le_of_lt (h _ (Nat.le_trans a ih)))
  induction e with
  | refl => exact Nat.le_refl _
  | @step d _ ih =>
    rw [repeatOp]
    exact Nat.le_trans ih (Nat.le_of_lt (h _ (Nat.le_trans a (w d))))

theorem repeated (h : Grows f) (a : hundredFourthEntry ≤ n) (e : 0 < k) :
    n < repeatOp f k n :=
  Nat.lt_of_lt_of_le (h n a) (moreSteps h a (j:=1) e)

theorem beyondKnuth (a : hundredFourthEntry ≤ x) (e : x ≤ y) :
    2 ^ repeatOp K x x < returns y := by
  have small : reserve 0 < hundredFourthEntry := by
    unfold hundredFourthEntry Canopy.value
    exact (raisedIncome growing).tall _
  have b := invest_grows (restarted y) (core (repeatOp reinvest y fuel))
  have d := Nat.le_trans e (Nat.le_of_lt (b.tall y))
  have l := Nat.le_trans fundedK (Nat.le_trans (Nat.le_of_lt small) (Nat.le_trans a d))
  unfold returns
  rw [repeatOp]
  unfold reinvest
  exact K_bound b l (twoBelow a) d

theorem startsLarger : Beats K returns := by
  intro x y a h
  have t := moreSteps kGrows a (j:=1) (Nat.le_trans (by decide) (twoBelow a))
  exact Nat.lt_of_le_of_lt t (Nat.lt_trans Nat.lt_two_pow_self (beyondKnuth a h))

theorem promoted (b : Beats f g) (u : Grows f) : Grows g :=
  fun n h => Nat.lt_trans (u n h) (b n n h (Nat.le_refl _))

theorem repeatBeats (h : Grows f) (p : Beats f g)
    (a : hundredFourthEntry ≤ n) (w : n ≤ m) (e : 0 < j) (z : j ≤ k) :
    repeatOp f j n < repeatOp g k m := by
  have t (i) : repeatOp f (i+1) n < repeatOp g (i+1) m := by
    induction i with
    | zero => exact p _ _ a w
    | succ i ih =>
      exact p (repeatOp f (i+1) n) (repeatOp g (i+1) m)
        (Nat.le_trans a (moreSteps h a (Nat.zero_le _))) (Nat.le_of_lt ih)
  cases j with
  | zero => exact False.elim ((Nat.lt_irrefl _) e)
  | succ i => exact Nat.lt_of_lt_of_le (t i) (moreSteps (promoted p h) (Nat.le_trans a w) z)

end
end Fusion.Bridge
