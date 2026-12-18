import CanopyCascade

namespace TreeColors
open ArrowRows Canopy.Witness
noncomputable section

attribute [local irreducible] hundredThirdEntry hundredFourthEntry Canopy.fuel Canopy.reserve
  budget Nova.limit Canopy.value

/-- The previous entry selects a height using only comparison functions.
The finite integer defined in ColorCanopy does not use this height. -/
def finalHeight := 2 ^ step (Summit.count Summit.rank104) hundredThirdEntry
def finalArgument := Canopy.tower finalHeight 1
def finalDistance := repeatOp cascade finalArgument finalArgument

theorem hundredFourthRoom : finalArgument < budget := by
  obtain ⟨y,a,h⟩ := hundredFourthIgnition
  have l : finalHeight < Nova.limit y := Nova.measure ⟨hundredThirdLarge,a⟩
  have e : finalHeight ≤ Nova.limit y+2 := Nat.le_trans (Nat.le_of_lt l) (Nat.le_add_right _ _)
  unfold budget
  exact Nat.lt_of_le_of_lt (Canopy.more_height e 1) (Nat.lt_trans h Canopy.funded_start)

theorem hundredFourthBase : hundredThirdEntry < finalArgument := by
  have h := Summit.rowDoubles Summit.rank104 hundredThirdLarge
  have a : hundredThirdEntry < finalHeight :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) h)
      Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le a (Canopy.tower_high _ 1)

theorem hundredFourthRadius {x : Nat} (h : 2 ≤ x) (w : x ≤ finalArgument) :
    2 ^ (2 ^ repeatOp cascade x x) < hundredFourthEntry := by
  unfold hundredFourthEntry
  exact massive h (Nat.lt_of_le_of_lt w hundredFourthRoom)

theorem hundredFourthExtent : 2^(2^finalDistance) < hundredFourthEntry :=
  hundredFourthRadius (Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 256) hundredThirdLarge)
    (Nat.le_of_lt hundredFourthBase)) (Nat.le_refl _)

theorem numericMargins {x y z : Nat} (h : 4 ≤ x) (l : x ≤ z) (p : 2^(2^z) < y) :
    2^z < y-x ∧ 2^z < y/x := by
  have a : x < 2^z := Nat.lt_of_le_of_lt l Nat.lt_two_pow_self
  have b := squareBound (2^z) (by omega)
  have e := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left (2^z) (show x+1 ≤ 2^z from a)) (Nat.lt_of_le_of_lt b p)
  rw [Nat.mul_succ] at e
  have z₀ : 2^z ≤ 2^z*x := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega,(Nat.le_div_iff_mul_le (by omega : 0 < x)).mpr ?_⟩
  rw [Nat.succ_mul]
  omega

theorem hundredFourthDistance :
    2^finalDistance < hundredFourthEntry - hundredThirdEntry ∧
    2^finalDistance < hundredFourthEntry / hundredThirdEntry := by
  have u {k} : finalArgument ≤ repeatOp cascade k finalArgument := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ _ ih => exact Nat.le_trans ih (Nat.le_of_lt (cascade_gain _))
  exact numericMargins (Nat.le_trans (by decide) hundredThirdLarge)
    (Nat.le_trans (Nat.le_of_lt hundredFourthBase) u) hundredFourthExtent

end
end TreeColors
