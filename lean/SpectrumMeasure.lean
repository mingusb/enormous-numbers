import SpectrumGain

namespace Spectrum
open Classical
noncomputable section

open TreeColors Chime TreeColors.ArrowRows TreeColors.Summit
attribute [local irreducible] Summit.count rank94 rank95 ArrowRows.step repeatOp
  PlotScale.unit Kinetic.pulse Kinetic.heat Kinetic.capacitor

/-- The input y need only dominate x. This form makes the estimate
independent of the choice of a site on an earlier frontier. -/
def pays (a f : Rate) :=
  ∀ ⦃x y⦄, fits x y → 2^(step (Summit.count a) x) < f y

variable {f a : Rate} {T : Map}

theorem pays.speed (u : pays a f) : fast f := by
  intro x h
  have t := Nat.lt_trans Nat.lt_two_pow_self (u (x:=x) ⟨h,Nat.le_refl _⟩)
  exact Nat.lt_trans (rowDoubles a h) t

theorem pays.covers (u : pays a f) : under (step (Summit.count a)) f :=
  fun _ _ h g => Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self (u ⟨h,g⟩))

theorem pays.raise (u : pays a f) (l : lifts T) (v : rising T) :
    pays (T (step (Summit.count a))) (fun y => Kinetic.pulse (T f y + 2)) := by
  intro x y w
  have hi := l _ _ (rowSpeed a) u.speed u.covers _ _ w.1 w.2
  have sz := v.preserves (rowSpeed a) x w.1
  have b := Nat.le_trans hi (ticks _)
  have h := w.1
  have d := report (by omega) b (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) b)
  unfold step at d ⊢
  rw [Summit.count]
  exact d

theorem earlier : pays rank95 (Cadence.heightAt Kinetic.pulse) := by
  intro x y w
  rw [rank95]
  exact Cadence.newAt w

theorem measured : pays (tide (step (Summit.count rank95))) ceiling :=
  earlier.raise respects veryFast

end
end Spectrum
