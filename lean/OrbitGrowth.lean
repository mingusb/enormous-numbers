import HarmonicsOrbit

namespace Orbit
open Classical
noncomputable section

open Chime TreeColors Spectrum Strata Substitution

theorem encoded : Spectrum.binary (fun i j => i ≤ limit (3^(j+1))) :=
  fromBox condition (Harmonics.Gate.or_condition Harmonics.desk Harmonics.Form.num) _ answers

structure expands (F : Climb) : Prop where
  again : ∀ {W}, enlarges W → enlarges (F W)
  margin : ∀ {W V U T p x}, enlarges W → grows V → pushes U → rising T → fast p → 256 ≤ x →
    2 * W V U T p x < F W V U T p x

variable {F : Climb} {W : Turn} {V : Shift} {U : Update} {T : Map} {p : Rate} {n m x : Nat}

theorem expands.each (a : expands F) (w : enlarges W) (n) :
    enlarges (circuit F W n) := by
  induction n with
  | zero => exact w
  | succ _ g => exact a.again g

theorem expands.order (a : expands F) (w : enlarges W) (g : grows V) (l : pushes U)
    (u : rising T) (s : fast p) (h : 256 ≤ x) (b : n ≤ m) :
    circuit F W n V U T p x ≤ circuit F W m V U T p x := by
  induction b with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have e := a.margin (a.each w k) g l u s h
    rw [circuit]
    omega

theorem expands.higher (a : expands F) (w : enlarges W) (g : grows V) (l : pushes U)
    (u : rising T) (s : fast p) (h : 256 ≤ x) (r : n < p x) :
    2 * circuit F W n V U T p x < beyond F W V U T p x :=
  Nat.lt_of_lt_of_le (a.margin (a.each w n) g l u s h) (a.order w g l u s h (n:=n+1) r)

theorem expands.next (a : expands F) : expands (beyond F) where
  again w := {
    again g := {
      again l := {
        rise := fun u p s x h => (((a.each w (p x)).again g).again l).rise u p s x h
        carry := fun u v p q s t d x y h b => Nat.le_trans
          ((((a.each w (p x)).again g).again l).carry u v p q s t d x y h b)
          (a.order w g l u t (Nat.le_trans h b) (d _ _ h b))
        margin := fun u s h => (((a.each w _).again g).again l).margin u s h
      }
      margin := fun l u s h => ((a.each w _).again g).margin l u s h
    }
    margin := fun g l u s h => (a.each w _).margin g l u s h
  }
  margin w g l u s h := a.higher w g l u s h (n:=0) (by have := s _ h;omega)

theorem root : expands cross where
  again w := w.next
  margin w g l u s h := w.higher g l u s h (n:=1) (by have := s _ h;omega)

theorem swift : rising flight :=
  (((root.next.next.again ground).again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem lift : lifts flight :=
  (((root.next.next.again ground).again Strata.base).again diagonal.more).carry
    Cadence.takesOff Cadence.carries

theorem measure : Spectrum.pays (flight (ArrowRows.step (Summit.count Summit.rank100))) limit :=
  Crescendo.measure.raise lift swift

end
end Orbit
