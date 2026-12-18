import ClockRare

namespace TreeColors.Summit
open ArrowRows ReturnLaw
noncomputable section
attribute [local irreducible] hundredFifthEntry hundredSixthEntry hundredSeventhEntry rank106

/-- The abscissa for comparing jumps. No clock invokes this ruler. -/
def rank107 (x : Nat) :=
  price [Horizon.reach (2^(x + step (count rank106) x))]

theorem strong107 (x : Nat) :
    2^(2^(x + step (count rank106) x)) < rank107 x := by
  let r := 2^(x + step (count rank106) x)
  have h : r < Horizon.reach r :=
    Nat.lt_of_lt_of_le (Horizon.above _) (Horizon.level _ (Nat.pow_pos (by decide)))
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) h) atLeastHalf

theorem doubleRow107 {x} (h : 256 ≤ x) :
    2 * step (count rank106) x < rank107 x := by
  have q : 2 ≤ 2^x := Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have t : 2 * step (count rank106) x ≤ 2^(x + step (count rank106) x) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul q (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Nat.lt_of_le_of_lt t (Nat.lt_trans Nat.lt_two_pow_self (strong107 x))

theorem beyond107 {x} (h : 256 ≤ x) : step (count rank106) x < rank107 x :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (doubleRow107 h)

theorem higher107 : Higher rank106 rank107 := fun _ h =>
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (indexUnder rank106 h) (by decide)) (doubleRow107 h)

end
end TreeColors.Summit
