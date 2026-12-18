import CanopyUpgrade

/-! The stage index and the depth of the next guiding route
can each be chosen using a bound from the preceding comparison. -/

namespace Canopy.Witness
open TreeColors (repeatOp)
noncomputable section

variable {b : Scale} {n k x : Nat}

def Z (x : Nat) := repeatOp H x x
def W (x : Nat) := K (upgrades H (K (Z x)) (Z x))

theorem staged (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (a : x < n) (k : Nat) :
    realizes b n 0 (stage b k) (repeatOp H k x) := by
  induction k with
  | zero => exact ⟨h,Nat.lt_trans a (w.tall n)⟩
  | succ k ih => exact Hbound w l _ _ ih

theorem insideCore (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (a : x < n) :
    realizes b n 0 (core b) (upgrades H (K (Z x)) (Z x)) := by
  have r := staged w l h a x
  have c : route n (atlas b) (K (Z x)) :=
    under (f:=stage b) (i:=x+1) a (pathOut l r)
  have e : realizes b n 0 (atlas b) (Z x) :=
    lift0 r (inside w (stage b) (Nat.le_of_lt a))
  exact returnTrip w c (Hbound w l) _ _ e

theorem extremely (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (a : x < n) :
    2 ≤ W x ∧ tower (W x+3) (b n) < finish b n := by
  have z := insideCore w l h a
  have q := K_mono z.1 (Nat.le_of_lt z.2)
  have u := uniformly (t:=core b) w (knuth _) l
  exact ⟨Nat.le_trans z.1 (Nat.le_of_lt (K_inflates z.1)),
    Nat.lt_of_le_of_lt (more_height (Nat.add_le_add_right q 3) _) u⟩

theorem onePass (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (a : x < n) : 2 ≤ W x ∧ W x < finish b n := by
  obtain ⟨m,d⟩ := extremely w l h a
  exact ⟨m, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 3) (tower_high _ _)) d⟩

end
end Canopy.Witness
