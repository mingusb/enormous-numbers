import DovetailFinance

namespace TreeColors
open Dovetail Horizon
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Code.width Dovetail.finish Horizon.span distance rush

/-- A much larger contributor. Its budget is an upper bound on length,
not a minimality claim. The longer words are padded with identities. -/
theorem hundredSixthFunding :
    ∃ l : List Code.Op, Code.legal l ∧ l.length = 8298 ∧
      Code.request l = Horizon.span hundredFifthEntry := by
  obtain ⟨l,h,e⟩ := Code.hasCapacity.padScript (d:=8298) (Nat.le_refl _)
  obtain ⟨a,b⟩ := memWords.mp h
  exact ⟨l,b,a,e⟩

theorem hundredSixthBudget : Horizon.span hundredFifthEntry < Code.width :=
  Code.hasCapacity.funded (by decide)

theorem hundredSixthDepth :
    hundredFifthEntry < rush hundredFifthEntry ∧
    rush hundredFifthEntry < distance hundredFifthEntry ∧
    distance hundredFifthEntry < Horizon.span hundredFifthEntry :=
  ⟨Horizon.climb (Nat.le_of_lt hundredFifthWins),Horizon.change (Nat.le_of_lt hundredFifthWins),
    Horizon.spread (Nat.lt_of_lt_of_le (by decide) hundredFifthLarge)⟩

theorem Horizon.haltCost {p : Job} {n} (h : p.valid) (c : p.cost ≤ n) :
    p.cost + delay p ≤ waitFor n := by
  unfold waitFor finish
  exact latest_le.mp (Nat.le_max_right _ _) p (memRoster.mpr ⟨h,Nat.lt_succ_of_le c⟩)

theorem Horizon.product {x y : Nat} (h : 2^(2^(Horizon.span x)) ≤ y) :
    105 * x * 10^(distance x + 1) < y := by
  have w : Horizon.span x < y := Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self h)
  unfold Horizon.span at w
  exact w

/-- At any lower cost level, even the last halt fits inside the
number of decimal zeros certified below. -/
theorem hundredSixthDelay {p : Job} (h : p.valid) (c : p.cost ≤ hundredFifthEntry) :
    p.cost + delay p ≤ distance hundredFifthEntry := by
  exact Nat.le_trans (Horizon.haltCost h c) (coversWait (Nat.le_of_lt hundredFifthWins))

theorem hundredSixthDeep {p : Job} (h : p.valid)
    (c : p.cost ≤ Horizon.span hundredFifthEntry) :
    hundredSixthEntry.testBit (address p) = true ↔ Stops p := by
  unfold hundredSixthEntry
  exact settles h (Nat.lt_of_le_of_lt c hundredSixthBudget)

theorem hundredSixthScale : 2^(2^(Horizon.span hundredFifthEntry)) ≤ hundredSixthEntry := by
  unfold hundredSixthEntry
  exact coverageSize (Nat.lt_of_le_of_lt (Nat.zero_le _) hundredSixthDepth.2.2)
    hundredSixthBudget

theorem hundredSixthDecimal :
    105 * hundredFifthEntry * 10^(distance hundredFifthEntry + 1) < hundredSixthEntry :=
  Horizon.product hundredSixthScale

end
end TreeColors
