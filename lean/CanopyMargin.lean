import CanopyDistance

namespace TreeColors
open Canopy Canopy.Witness
noncomputable section

attribute [local irreducible] hundredThirdEntry hundredFourthEntry Canopy.reserve budget

def lastArrows := repeatOp K hundredThirdEntry hundredThirdEntry

theorem hundredFourthArrows : 2 ^ (2 ^ lastArrows) < hundredFourthEntry := by
  have l : hundredThirdEntry < reserve 0 := by
    have q := Nat.lt_trans hundredFourthBase hundredFourthRoom
    unfold budget at q
    exact q
  have d := Nat.lt_trans l (growing.tall _)
  have a : lastArrows ≤ run reserve (Canopy.stage reserve hundredThirdEntry) (reserve 0) :=
    K_stage growing fundedK (Nat.le_trans (by decide) hundredThirdLarge) (Nat.le_of_lt d) _
  have c := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) a) (visited growing d)
  unfold hundredFourthEntry Canopy.value Canopy.finish
  exact Nat.lt_trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_trans c (centre growing _)))
    (mirror growing _ _)

theorem hundredFourthArrowMargins :
    2 ^ lastArrows < hundredFourthEntry - hundredThirdEntry ∧
    2 ^ lastArrows < hundredFourthEntry / hundredThirdEntry := by
  have t : 2 ≤ hundredThirdEntry := Nat.le_trans (by decide) hundredThirdLarge
  have h (k) : hundredThirdEntry ≤ repeatOp K k hundredThirdEntry := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k a => exact Nat.le_trans a (Nat.le_of_lt (K_inflates (Nat.le_trans t a)))
  exact numericMargins (Nat.le_trans (by decide) hundredThirdLarge)
    (h _) hundredFourthArrows

theorem hundredFourthEscape (q) :
    ¬computes (run reserve (core reserve)) q (finish reserve) :=
  outside growing q

theorem hundredFourthRoute {b n u g t k} (w : Growing b) (p : route n t k)
    (h : realizes b n 1 u g) :
    realizes b n 1 (explore t u) (upgrades g k) := returnTrip w p h

end
end TreeColors
