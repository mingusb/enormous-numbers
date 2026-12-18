import ReturnRates

namespace TreeColors.Summit
open ArrowRows ReturnLaw ReturnLaw.Transfer
noncomputable section
attribute [local irreducible] hundredSixthEntry hundredSeventhEntry ReturnLaw.first rank107

theorem fixedRoom {a y : Nat} (ha : 256 ≤ a) (e : 2^(2^(2^a)) ≤ y) :
    128 * 8726 < y := by
  have g : 21 ≤ 2^(2^a) := Nat.le_trans (by decide : 21 ≤ 256)
    (Nat.le_trans ha (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_of_lt Nat.lt_two_pow_self)))
  exact Nat.lt_of_lt_of_le (by decide : 128*8726 < 2^21)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) g) e)

theorem measured107 {x} (h : x ≤ hundredSixthEntry) :
    2^(step (count rank107) x) ≤ hundredSeventhEntry := by
  have w := callNat (represent Dovetail.Code.hasTide) (numeral x)
  unfold hundredSeventhEntry
  exact priceAt w (Nat.succ_le_of_lt (Nat.max_lt.mpr ⟨fixedRoom hundredSixthLarge firstBound,
    Nat.lt_of_le_of_lt h firstLarger⟩))

theorem transfer107 {x} (w : fits x hundredSixthEntry) :
    fits (step (count rank107) x) hundredSeventhEntry ∧
    step (count rank107) x < hundredSeventhEntry := by
  have u := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (measured107 w.2)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank107 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end
end TreeColors.Summit
