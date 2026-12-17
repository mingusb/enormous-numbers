import HarmonicsOctave

namespace Octave
open Classical
noncomputable section

open Strata Chime TreeColors Spectrum

theorem authorized : Spectrum.binary (fun i j => i ≤ Bindery.tranche limit j) :=
  fromBox condition (Harmonics.Gate.oc_condition Harmonics.desk Harmonics.Form.num) _ answers

theorem visible : ∃ n, ninetySeventhEntry ≤ n ∧ Bindery.included Bindery.catalogues (limit n + 1) :=
  Bindery.reach authorized

theorem each (n : Nat) : grows (variations n) := by
  induction n with
  | zero => exact Strata.base
  | succ _ g => exact g.next

theorem stage (n : Nat) : rising (part n) :=
  ((each n).again diagonal.more).rise Cadence.takesOff

theorem transport (n : Nat) : lifts (part n) :=
  ((each n).again diagonal.more).carry Cadence.takesOff Cadence.carries

variable {p : Rate} {x n m : Nat}

theorem leap (n) (t : fast p) (h : 256 ≤ x) : 2*part n p x < part (n+1) p x :=
  (each n).dominates diagonal.more Cadence.takesOff t h (n:=1) (by have := t x h;omega)

theorem ordered (t : fast p) (h : 256 ≤ x) (a : n ≤ m) : part n p x ≤ part m p x := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih <| Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_of_lt (leap k t h))

theorem ahead (t : fast p) (h : 256 ≤ x) (a : n < p x) : 2*part n p x < tune p x :=
  Nat.lt_of_lt_of_le (leap n t h) (ordered t h a)

theorem swift : rising tune := fun p t x h => stage (p x) p t x h

theorem lift : lifts tune := fun p q s t a x y h b =>
  Nat.le_trans (transport _ p q s t a x y h b) (ordered t (Nat.le_trans h b) (a x y h b))

theorem measure : Spectrum.pays (tune (ArrowRows.step (Summit.count Summit.rank97))) limit :=
  Strata.measure.raise lift swift

end
end Octave
