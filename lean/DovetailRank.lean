import DovetailCoverage

namespace TreeColors.Summit
open ArrowRows
noncomputable section
attribute [local irreducible] Fusion.medium Fusion.Bridge.index
  hundredFifthEntry hundredSixthEntry

/-- A measuring instrument for the common chart, not part of the machine. -/
def rank106 (x : Nat) := Fusion.mass 1 (x + 4096)

theorem strong106 (x : Nat) :
    2^(x+4096 + step (count rank105) x) < rank106 x := by
  have h : 2700+48 ≤ x+4096 :=
    Nat.le_trans (by decide : 2700+48 ≤ 4096) (Nat.le_add_left _ _)
  have k : x ≤ Fusion.mass 0 (x+4096) := by
    rw [Fusion.mass,Fusion.population]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  exact Fusion.follows Fusion.Bridge.chargeReady h k

theorem doubleRow106 {x} (h : 256 ≤ x) : 2 * step (count rank105) x < rank106 x := by
  have c : 1 ≤ x+4096 := Nat.le_trans (by decide : 1 ≤ 256)
    (Nat.le_trans h (Nat.le_add_right _ _))
  have e : 2 * step (count rank105) x < 2 * 2^step (count rank105) x :=
    Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
  apply Nat.lt_trans (Nat.lt_of_lt_of_le e ?_) (strong106 x)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) c))

theorem beyond106 {x} (h : 256 ≤ x) : step (count rank105) x < rank106 x :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (doubleRow106 h)

theorem higher106 : Higher rank105 rank106 := fun _ h =>
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (indexUnder rank105 h) (by decide)) (doubleRow106 h)

end
end TreeColors.Summit
