import ClockAllRuns
import ReturnMinimum

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

open TreeColors
attribute [local irreducible] archive first hundredSixthEntry

def bank := lengths palette first

theorem fullMinimum : ExactMinimum bank hundredSeventhEntry :=
  leastPrice bank

theorem exactSize : hundredSeventhEntry = 2^cost bank := optimum bank

attribute [local irreducible] hundredSeventhEntry

/-- A single walk in the bank suffices for the lower bound. Even if all
questions except its last one are discarded, every feasible deck is large. -/
theorem rare {t : Nat} (h : t ≤ 106*hundredSixthEntry) :
    ∃ n ∈ bank, charge t archive ≤ n ∧
      2^(charge t archive) ≤ price [n] ∧ price [n] ∣ hundredSeventhEntry ∧
      ∀ k, Terminal [n] k → charge t archive < k := by
  obtain ⟨n,hn,lim⟩ := oneWalk (Nat.le_of_lt (within _)) enough h
  have u : 2^(charge t archive) ≤ price [n] := by
    unfold archive
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) lim) atLeastHalf
  unfold archive at *
  unfold bank hundredSeventhEntry survey
  exact ⟨n,hn,lim,u,includes hn,fun _ e =>
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_trans u (minAgainst e))⟩

theorem allDigits {t : Nat} (h : t ≤ 106*hundredSixthEntry) :
    2^(charge t archive) ≤ hundredSeventhEntry := by
  obtain ⟨_,_,_,big,divides,_⟩ := rare h
  exact Nat.le_trans big (Nat.le_of_dvd fullMinimum.2.2.1 divides)

end
end ReturnLaw.Transfer
