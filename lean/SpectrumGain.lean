import SpectrumStages

namespace Spectrum
open Classical
noncomputable section

open Chime TreeColors

/-- Accelerate a whole transformation while preserving comparisons. -/
structure pushes (U : Map → Map) : Prop where
  rise : ∀ {T}, rising T → rising (U T)
  carry : ∀ {T}, rising T → lifts T → lifts (U T)
  margin : ∀ {T p x}, rising T → fast p → 256 ≤ x → 2*T p x < U T p x

variable {T : Map} {U : Map → Map} {p q : Rate} {x y n m : Nat}

theorem pushes.up (l : pushes U) (u : rising T) (i) : rising (stages U T i) := by
  induction i with
  | zero => exact u
  | succ _ ih => exact l.rise ih

theorem pushes.travels (l : pushes U) (u : rising T) (v : lifts T) (i) :
    lifts (stages U T i) := by
  induction i with
  | zero => exact v
  | succ j ih => exact l.carry (l.up u j) ih

theorem pushes.steady (l : pushes U) (u : rising T) (s : fast p)
    (h : 256 ≤ x) (d : n ≤ m) : stages U T n p x ≤ stages U T m p x := by
  induction d with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have a := l.margin (l.up u j) s h
    rw [stages]
    omega

theorem pushes.gain (l : pushes U) (u : rising T) (s : fast p)
    (h : 256 ≤ x) (d : n < p x) :
    2 * stages U T n p x < chorus U T p x :=
  Nat.lt_of_lt_of_le (l.margin (l.up u n) s h) (l.steady u s h (n:=n+1) d)

theorem pushes.more (l : pushes U) : pushes (chorus U) where
  rise u p s x h := l.up u (p x) p s x h
  carry u v p q s t a x y h g := Nat.le_trans
    (l.travels u v (p x) p q s t a x y h g) (l.steady u t (Nat.le_trans h g) (a _ _ h g))
  margin u s h := l.gain u s h (n:=0) (by have := s _ h; omega)

theorem diagonal : pushes Cadence.sweep where
  rise := fun h => Cadence.rises h
  carry := fun h => Cadence.obeys h
  margin := by
    intro T p x u s h
    have a : T p x ≤ advance T p x x := u.monotone s h (show 1 ≤ x by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a) (Cadence.overtakes u s h)

theorem veryFast : rising tide := diagonal.more.more.rise Cadence.takesOff

theorem respects : lifts tide := diagonal.more.more.carry Cadence.takesOff Cadence.carries

end
end Spectrum
