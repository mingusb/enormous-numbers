import HarmonicsZenith

namespace Zenith
open Classical
noncomputable section
open Orbit (Climb Turn expands)
open Chime TreeColors Spectrum Strata Substitution

theorem encoded : Spectrum.binary (Galleries.cover limit) :=
  fromBox condition (Harmonics.Gate.zn_condition Harmonics.desk Harmonics.Form.num) _ answers

structure ascends (D : Drive) : Prop where
  again : ∀ {F}, expands F → expands (D F)
  margin : ∀ {F W V U T p x}, expands F → enlarges W → grows V → pushes U → rising T →
    fast p → 256 ≤ x → 2 * F W V U T p x < D F W V U T p x

variable {D : Drive} {F : Climb} {W : Turn} {V : Shift} {U : Update} {T : Map}
  {p : Rate} {n m x : Nat}

theorem ascends.each (a : ascends D) (b : expands F) (n) :
    expands (cycles D F n) := by
  induction n with
  | zero => exact b
  | succ _ g => exact a.again g

theorem ascends.order (a : ascends D) (b : expands F) (w : enlarges W)
    (g : grows V) (l : pushes U) (u : rising T) (s : fast p) (h : 256 ≤ x) (c : n ≤ m) :
    cycles D F n W V U T p x ≤ cycles D F m W V U T p x := by
  induction c with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have e := a.margin (a.each b k) w g l u s h
    rw [cycles]
    omega

theorem ascends.higher (a : ascends D) (b : expands F) (w : enlarges W)
    (g : grows V) (l : pushes U) (u : rising T) (s : fast p) (h : 256 ≤ x) (c : n < p x) :
    2 * cycles D F n W V U T p x < surge D F W V U T p x :=
  Nat.lt_of_lt_of_le (a.margin (a.each b n) w g l u s h) (a.order b w g l u s h (n:=n+1) c)

theorem ascends.next (a : ascends D) : ascends (surge D) where
  again b := {
    again w := {
      again g := {
        again l := {
          rise := fun u p s x h => ((((a.each b (p x)).again w).again g).again l).rise u p s x h
          carry := fun u v p q s t d x y h z => Nat.le_trans
            (((((a.each b (p x)).again w).again g).again l).carry u v p q s t d x y h z)
            (a.order b w g l u t (Nat.le_trans h z) (d _ _ h z))
          margin := fun u s h => ((((a.each b _).again w).again g).again l).margin u s h
        }
        margin := fun l u s h => (((a.each b _).again w).again g).margin l u s h
      }
      margin := fun g l u s h => ((a.each b _).again w).margin g l u s h
    }
    margin := fun w g l u s h => (a.each b _).margin w g l u s h
  }
  margin b w g l u s h := a.higher b w g l u s h (n:=0) (by have := s _ h; omega)

theorem root : ascends Orbit.beyond where
  again b := b.next
  margin b w g l u s h := b.higher w g l u s h (n:=1) (by have := s _ h;omega)

theorem swift : rising flight :=
  ((((root.next.next.again Orbit.root).again ground).again Strata.base).again diagonal.more).rise
    Cadence.takesOff

theorem lift : lifts flight :=
  ((((root.next.next.again Orbit.root).again ground).again Strata.base).again diagonal.more).carry
    Cadence.takesOff Cadence.carries

theorem oldStage (k) : Apogee.variations k = cycles Orbit.beyond Substitution.cross k := by
  induction k with
  | zero => rfl
  | succ k h => rw [Apogee.variations,cycles,h]

/-- Keep the fast function and its input fixed. -/
theorem stronger (s : fast p) (h : 256 ≤ x) : 2 * Apogee.tune p x < flight p x := by
  unfold Apogee.tune Apogee.part
  rw [oldStage]
  exact root.next.higher Orbit.root ground Strata.base diagonal.more Cadence.takesOff
    s h (n:=1) (by have := s x h;omega)

theorem measure : Spectrum.pays (flight (ArrowRows.step (Summit.count Summit.rank102))) limit :=
  Apogee.measure.raise lift swift

end
end Zenith
