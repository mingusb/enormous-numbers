import HarmonicsSubstitution

namespace Substitution
open Classical
noncomputable section

open Chime TreeColors Spectrum Strata

theorem encoded : Spectrum.binary (fun i j => i ≤ limit (Tickets.area j)) :=
  fromBox passage (Harmonics.Gate.su_passage Harmonics.desk Harmonics.Form.num) _ answer

theorem duration : ∃ m, ninetyEighthEntry ≤ m ∧ limit m < Tickets.supply Tickets.schedule :=
  Tickets.horizon encoded

structure enlarges (W : Shift → Shift) : Prop where
  again : ∀ {V}, grows V → grows (W V)
  margin : ∀ {V U T p x}, grows V → pushes U → rising T → fast p → 256 ≤ x →
    2 * V U T p x < W V U T p x

variable {W : Shift → Shift} {V : Shift} {U : Update} {T : Map} {p : Rate} {n m x : Nat}

theorem enlarges.each (w : enlarges W) (g : grows V) (i : Nat) : grows (recur W V i) := by
  induction i with
  | zero => exact g
  | succ _ v => exact w.again v

theorem enlarges.order (w : enlarges W) (g : grows V) (l : pushes U) (u : rising T)
    (s : fast p) (h : 256 ≤ x) (r : n ≤ m) :
    recur W V n U T p x ≤ recur W V m U T p x := by
  induction r with
  | refl => exact Nat.le_refl _
  | @step k _ a =>
    have v := w.margin (w.each g k) l u s h
    rw [recur]
    omega

theorem enlarges.higher (w : enlarges W) (g : grows V) (l : pushes U) (u : rising T)
    (s : fast p) (h : 256 ≤ x) (r : n < p x) : 2 * recur W V n U T p x < cross W V U T p x :=
  Nat.lt_of_lt_of_le (w.margin (w.each g n) l u s h) (w.order g l u s h (n:=n+1) r)

theorem enlarges.next (w : enlarges W) : enlarges (cross W) where
  again g := {
    again := fun l => {
      rise := fun u p s x h => ((w.each g (p x)).again l).rise u p s x h
      carry := fun u v p q s t a x y h b => Nat.le_trans
        (((w.each g (p x)).again l).carry u v p q s t a x y h b)
        (w.order g l u t (Nat.le_trans h b) (a _ _ h b))
      margin := fun u s h => ((w.each g _).again l).margin u s h
    }
    margin := fun l u s h => (w.each g _).margin l u s h
  }
  margin g l u s h := w.higher g l u s h (n:=0) (by have := s _ h; omega)

theorem ground : enlarges Strata.ring where
  again g := g.next
  margin g l u s h := g.dominates l u s h (n:=1) (by have := s _ h;omega)

theorem swift : rising stepUp :=
  ((ground.next.next.again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem ascends : lifts stepUp :=
  ((ground.next.next.again Strata.base).again diagonal.more).carry Cadence.takesOff Cadence.carries

theorem measure : Spectrum.pays (stepUp (ArrowRows.step (Summit.count Summit.rank98))) limit :=
  Octave.measure.raise ascends swift

end
end Substitution
