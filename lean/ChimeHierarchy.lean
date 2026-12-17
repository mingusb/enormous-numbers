import HarmonicsPerformed

namespace Chime
open TreeColors
noncomputable section

def fast (g : Rate) := ∀ x, 256 ≤ x → 2*x < g x
def rising (T : Rate → Rate) := ∀ g, fast g → ∀ x, 256 ≤ x → 2*g x < T g x
def under (p q : Rate) := ∀ x y, 256 ≤ x → x ≤ y → p x ≤ q y
def lifts (T : Rate → Rate) :=
  ∀ p q, fast p → fast q → under p q → under (T p) (T q)

variable {p q : Rate} {T : Rate → Rate} {x y m n : Nat}

theorem runUp (s : fast p) (h : 256 ≤ x) (i) : x ≤ run p x i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have u := s _ (Nat.le_trans h ih)
    rw [run]
    omega

theorem runMore (s : fast p) (h : 256 ≤ x) (w : n ≤ m) :
    run p x n ≤ run p x m := by
  induction w with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    have u := s _ (Nat.le_trans h (runUp s h i))
    rw [run]
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      (Nat.le_of_lt u))

theorem promoRises : rising promote := by
  intro p s x h
  have e := s x h
  have a : 2*p x < run p x 2 := s _ (by change 256 ≤ p x; omega)
  exact Nat.lt_of_lt_of_le a (runMore s h (by omega : 2 ≤ p x))

theorem promoLifts : lifts promote := by
  intro p q s t e x y h g
  have v (i) : run p x i ≤ run q y i := by
    induction i with
    | zero => exact g
    | succ i ih => exact e _ _ (Nat.le_trans h (runUp s h i)) ih
  exact Nat.le_trans (v _) (runMore t (Nat.le_trans h g) (e _ _ h g))

theorem rising.preserves (u : rising T) (s : fast p) : fast (T p) := by
  intro x h
  have := s x h
  have := u p s x h
  omega

theorem rising.repeated (u : rising T) (s : fast p) (i) : fast (advance T p i) := by
  induction i with
  | zero => exact s
  | succ _ ih => exact u.preserves ih

theorem rising.monotone (u : rising T) (s : fast p) (h : 256 ≤ x) (w : n ≤ m) :
    advance T p n x ≤ advance T p m x := by
  induction w with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    have a := u _ (u.repeated s i) x h
    rw [advance]
    omega

theorem rising.atLeast (u : rising T) (s : fast p) (h : 256 ≤ x) (w : 1 ≤ n) :
    2*p x < advance T p n x :=
  Nat.lt_of_lt_of_le (u p s x h) (u.monotone s h w)

theorem lifts.repeated (l : lifts T) (u : rising T) (s : fast p) (t : fast q)
    (e : under p q) (w : n ≤ m) :
    under (advance T p n) (advance T q m) := by
  have v (i) : under (advance T p i) (advance T q i) := by
    induction i with
    | zero => exact e
    | succ i ih => exact l _ _ (u.repeated s i) (u.repeated t i) ih
  intro x y h g
  exact Nat.le_trans (v n x y h g) (u.monotone t (Nat.le_trans h g) w)

theorem firstRises : rising first := by
  intro p s x h
  have := s x h
  exact promoRises.atLeast s h (by omega : 1 ≤ p x)

theorem firstLifts : lifts first := by
  intro p q s t e x y h g
  exact (promoLifts.repeated promoRises s t e (e _ _ h g)) _ _ h g

theorem secondRises : rising second := by
  intro p s x h
  have := firstRises.preserves s x h
  exact firstRises.atLeast s h (by omega : 1 ≤ first p x)

theorem secondLifts : lifts second := by
  intro p q s t e x y h g
  exact (firstLifts.repeated firstRises s t e (firstLifts p q s t e _ _ h g)) _ _ h g

end
end Chime
