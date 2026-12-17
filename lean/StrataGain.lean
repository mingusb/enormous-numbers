import HarmonicsStrata

namespace Strata
open Classical
noncomputable section

open Chime TreeColors Spectrum

theorem game : Spectrum.binary (fun i j => i ≤ limit (j+1)) :=
  fromBox pass (Harmonics.Gate.st_pass Harmonics.desk Harmonics.Form.num) _ passes

theorem countPermutations :
    ∃ n, ninetySixthEntry ≤ n ∧ Locks.factorial (limit n + 1) ≤ ninetySeventhEntry :=
  Locks.groupBound game

structure grows (V : Update → Update) : Prop where
  again : ∀ {U}, pushes U → pushes (V U)
  margin : ∀ {U T p x}, pushes U → rising T → fast p → 256 ≤ x →
    2 * U T p x < V U T p x

variable {T : Map} {U : Update} {V : Update → Update} {p q : Rate} {x y n m : Nat}

theorem grows.each (g : grows V) (l : pushes U) (i) : pushes (levels V U i) := by
  induction i with
  | zero => exact l
  | succ _ ih => exact g.again ih

theorem grows.ordered (g : grows V) (l : pushes U) (u : rising T)
    (s : fast p) (h : 256 ≤ x) (d : n ≤ m) :
    levels V U n T p x ≤ levels V U m T p x := by
  induction d with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have a := g.margin (g.each l j) u s h
    rw [levels]
    omega

theorem grows.dominates (g : grows V) (l : pushes U) (u : rising T) (s : fast p)
    (h : 256 ≤ x) (d : n < p x) :
    2 * levels V U n T p x < ring V U T p x :=
  Nat.lt_of_lt_of_le (g.margin (g.each l n) u s h) (g.ordered l u s h (n:=n+1) d)

theorem grows.next (g : grows V) : grows (ring V) where
  again l := {
    rise := fun u p s x h => (g.each l (p x)).rise u p s x h
    carry := fun u v p q s t a x y h b => Nat.le_trans
      ((g.each l (p x)).carry u v p q s t a x y h b)
      (g.ordered l u t (Nat.le_trans h b) (a _ _ h b))
    margin := fun u s h => (g.each l _).margin u s h
  }
  margin l u s h := g.dominates l u s h (n:=0) (by have := s _ h; omega)

theorem base : grows chorus where
  again := fun u => u.more
  margin := by
    intro U T p x l u s h
    have v := s _ h
    exact l.gain u s h (n:=1) (by omega)

theorem swift : rising peak :=
  (base.next.next.again diagonal.more).rise Cadence.takesOff

theorem liftsPeak : lifts peak :=
  (base.next.next.again diagonal.more).carry Cadence.takesOff Cadence.carries

theorem measure : Spectrum.pays (peak (ArrowRows.step (Summit.count Summit.rank96))) limit :=
  Spectrum.measured.raise liftsPeak swift

end
end Strata
