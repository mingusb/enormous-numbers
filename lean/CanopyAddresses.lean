import CanopySize
import CanopyCapital
import ColorPlot

namespace Canopy.Witness
open TreeColors
noncomputable section
set_option exponentiation.threshold 512

set_option maxRecDepth 3072 in
theorem knuthAddress : height (advance giant) = 532 := by decide +kernel

attribute [local irreducible] reserve fuel Nova.limit TreeColors.hundredThirdEntry

theorem range {q : Net} (h : height (advance q) ≤ 2^512) :
    port (advance q)+1 ≤ reserve 0 := by
  obtain ⟨y,a,v⟩ := hundredFourthIgnition
  have e : 2^512 ≤ 2^(ArrowRows.step (Summit.count Summit.rank104) hundredThirdEntry) :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_trans (Nat.mul_le_mul_left 2 hundredThirdLarge)
        (Nat.le_of_lt (Summit.rowDoubles Summit.rank104 hundredThirdLarge)))
  have z : 2^(ArrowRows.step (Summit.count Summit.rank104) hundredThirdEntry) < Nova.limit y :=
    Nova.measure ⟨hundredThirdLarge,a⟩
  have d := Nat.le_trans h (Nat.le_trans e (Nat.le_trans (Nat.le_of_lt z)
    (Nat.le_add_right _ 2)))
  exact Nat.lt_of_le_of_lt (Nat.le_trans (lengthBound _) (more_height d 1))
    (Nat.lt_trans v funded_start)

theorem fundedK : port (advance giant)+1 ≤ reserve 0 := by
  apply range
  rw [knuthAddress]
  exact Nat.le_trans (by decide : 532 ≤ 2^10) (Nat.pow_le_pow_right (by decide) (by decide))

theorem K_inflates {x} (h : 2 ≤ x) : x < K x :=
  (PlotScale.vertical h x).2 _ (Nat.le_trans (by decide) h)

theorem K_mono {x y} (h : 2 ≤ x) (a : x ≤ y) : K x ≤ K y :=
  Nat.le_trans (PlotScale.bases h a x _ _ a) (PlotScale.levels (Nat.le_trans h a) a y)

theorem reflectedK {b : Scale} (w : Growing b) (t : Tree) {n : Nat}
    (l : port (advance giant)+1 ≤ n) :
    K (run b t n) < run b (reflect b t) n := by
  have r := uniformly (t:=t) w (knuth _) l
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 3) (tower_high _ _)) r

end
end Canopy.Witness
