import FusionRenewal

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open TreeColors Canopy.Witness
attribute [local irreducible] hundredFourthEntry hundredFifthEntry
  returns reserve fuel Witness.K core

def promotedAt (f : Scale) (n : Nat) := repeatOp f n n
structure Lift (t : Scale → Scale) : Prop where
  carries : ∀ {f}, Grows f → Grows (t f)
  beats : ∀ {f g}, Grows f → Beats f g → Beats (t f) (t g)
  expands : ∀ {f}, Grows f → ∀ x, hundredFourthEntry ≤ x → f x < t f x

variable {t : Scale → Scale} {f g : Scale} {j k x y : Nat}

theorem aStep (h : hundredFourthEntry ≤ x) : 0 < x :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) (twoBelow h)

theorem monoK {x y} (a : hundredFourthEntry ≤ x) (e : x ≤ y) : K x ≤ K y :=
  K_mono (twoBelow a) e

theorem firstLift : Lift promotedAt where
  carries h x a := repeated h a (aStep a)
  beats h b _ _ a e := repeatBeats h b a e (aStep a) e
  expands {f} h x a := by
    have s : hundredFourthEntry ≤ f x := Nat.le_trans a (Nat.le_of_lt (h _ a))
    exact Nat.lt_of_lt_of_le (h _ s) (moreSteps h a (j:=2) (twoBelow a))

def over (t : Scale → Scale) (f : Scale) (x : Nat) := repeatOp t x f x

theorem Lift.iteration (u : Lift t) (h : Grows f) (n) :
    Grows (repeatOp t n f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [repeatOp];exact u.carries ih

theorem Lift.extended (u : Lift t) (h : Grows f) (a : hundredFourthEntry ≤ x)
    (l : j ≤ k) : repeatOp t j f x ≤ repeatOp t k f x := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    rw [repeatOp]
    exact Nat.le_trans ih (Nat.le_of_lt (u.expands (u.iteration h _) x a))

theorem Lift.diagonalize (u : Lift t) : Lift (over t) where
  carries h x a := u.iteration h x x a
  beats {f g} h b x y a e := by
    have q (n) : Beats (repeatOp t n f) (repeatOp t n g) := by
      induction n with
      | zero => exact b
      | succ n ih => exact u.beats (u.iteration h n) ih
    exact Nat.lt_of_lt_of_le (q x x y a e)
      (u.extended (promoted b h) (Nat.le_trans a e) e)
  expands h x a := Nat.lt_of_lt_of_le (u.expands h x a)
    (u.extended h a (j:=1) (aStep a))

theorem promotedTier (i : Nat) (f : Scale) :
    repeatOp promotedAt i f = Altitude.tier f i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [repeatOp,ih];rfl

theorem diagLift : Lift diagonal := by
  have h : over promotedAt = diagonal := by
    funext f n
    exact congrFun (promotedTier n f) n
  rw [← h]
  exact firstLift.diagonalize

theorem further : Lift horizon := diagLift.diagonalize

theorem distanceLift : Lift distance where
  carries h := firstLift.carries (further.carries h)
  beats h b := firstLift.beats (further.carries h) (further.beats h b)
  expands h x a := Nat.lt_trans (further.expands h x a)
    (firstLift.expands (further.carries h) x a)

theorem distanceBeatsK : Beats K (distance K) :=
  fun _ _ a e => Nat.lt_of_le_of_lt (monoK a e)
    (distanceLift.expands kGrows _ (Nat.le_trans a e))

def span (f : Scale) (x : Nat) := repeatOp (distance f) x x

theorem extra (h : hundredFourthEntry ≤ x) :
    repeatOp K x x < span K x :=
  repeatBeats kGrows distanceBeatsK h (Nat.le_refl _) (aStep h) (Nat.le_refl _)

theorem stronger (h : hundredFourthEntry ≤ x) : span K x < span returns x :=
  repeatBeats (distanceLift.carries kGrows) (distanceLift.beats kGrows startsLarger)
    h (Nat.le_refl _) (aStep h) (Nat.le_refl _)

end
end Fusion.Bridge
