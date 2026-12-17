import HarmonicsCrescendo

namespace Crescendo
open Classical
noncomputable section

open Strata Chime TreeColors Spectrum

theorem authorized : Spectrum.binary (fun i j => i ≤ limit (2^j+1)) :=
  fromBox condition (Harmonics.Gate.cr_condition Harmonics.desk Harmonics.Form.num) _ answers

theorem each (n : Nat) : Substitution.enlarges (variations n) := by
  induction n with
  | zero => exact Substitution.ground
  | succ _ g => exact g.next

theorem stage (n : Nat) : rising (part n) :=
  (((each n).again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem transport (n : Nat) : lifts (part n) :=
  (((each n).again Strata.base).again diagonal.more).carry Cadence.takesOff Cadence.carries

variable {p : Rate} {x n m : Nat}

theorem leap (n) (t : fast p) (h : 256 ≤ x) : 2*part n p x < part (n+1) p x :=
  (each n).higher Strata.base diagonal.more Cadence.takesOff t h (n:=1) (by have := t x h;omega)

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

theorem measure : Spectrum.pays (tune (ArrowRows.step (Summit.count Summit.rank99))) limit :=
  Substitution.measure.raise lift swift


attribute [local irreducible] Tickets.supply Tickets.schedule Caucus.population ninetyNinthEntry

theorem book {n j a : Nat} (u : a = 2^n+1) (h : n ≤ j) : a ≤ 2^j+1 :=
  u.symm ▸ Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) 1

theorem bump {u i n : Nat} (a : i ≤ u+1) (b : u < n) : i ≤ n := Nat.le_trans a b

theorem enrolled {x} (w : ArrowRows.fits x ninetyNinthEntry) :
    2^(ArrowRows.step (Summit.count (tune (ArrowRows.step (Summit.count Summit.rank99)))) x)
      + 1 < Caucus.population := by
  apply Caucus.reach authorized
  · intro i u j b
    have v := book ninetyNinthReader b
    exact bump u (measure ⟨w.1,Nat.le_trans w.2 v⟩)
  exact ⟨_,fun _ d => d⟩

end
end Crescendo
