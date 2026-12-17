import CadenceHeight

namespace Cadence
open Classical
noncomputable section


open TreeColors Chime
variable {T : Rate → Rate} {p q : Rate} {x y n m : Nat}

theorem faster (u : rising T) : rising (accelerate T) := by
  intro p s x h
  have := u.preserves s x h
  exact u.atLeast s h (show 1 ≤ T p x by omega)

theorem follows (u : rising T) (l : lifts T) : lifts (accelerate T) := by
  intro p q s t e x y h g
  exact (l.repeated u s t e (l p q s t e _ _ h g)) _ _ h g

theorem risingShelf (u : rising T) (i) : rising (shelves T i) := by
  induction i with
  | zero => exact u
  | succ _ ih => exact faster ih

theorem liftsShelf (u : rising T) (l : lifts T) (i) : lifts (shelves T i) := by
  induction i with
  | zero => exact l
  | succ j ih => exact follows (risingShelf u j) ih

theorem shelfOrder (u : rising T) (s : fast p) (h : 256 ≤ x) (w : n ≤ m) :
    shelves T n p x ≤ shelves T m p x := by
  induction w with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    have sz := (risingShelf u i).preserves s x h
    have r := (risingShelf u i).monotone s h (show 1 ≤ shelves T i p x by omega)
    exact Nat.le_trans ih r

theorem rises (u : rising T) : rising (sweep T) :=
  fun p s x h => risingShelf u (p x) p s x h

theorem obeys (u : rising T) (l : lifts T) : lifts (sweep T) := by
  intro p q s t e x y h g
  exact Nat.le_trans (liftsShelf u l (p x) p q s t e x y h g)
    (shelfOrder u t (Nat.le_trans h g) (e _ _ h g))

theorem overtakes (u : rising T) (s : fast p) (h : 256 ≤ x) :
    2 * advance T p x x < sweep T p x := by
  have sz := u.preserves s x h
  have v := s x h
  have g := u _ (u.repeated s x) x h
  have a := u.monotone s h (show x+1 ≤ T p x by omega)
  have b := shelfOrder u s h (show 1 ≤ p x by omega)
  exact Nat.lt_of_lt_of_le g (Nat.le_trans a b)

theorem takesOff : rising flight := rises (rises secondRises)

theorem carries : lifts flight := obeys (rises secondRises) (obeys secondRises secondLifts)

end
end Cadence
