import DovetailPopulation
import DovetailSize
import FusionShadow

namespace TreeColors
open Dovetail
noncomputable section
attribute [local irreducible] hundredFifthEntry hundredSixthEntry Code.width

theorem hundredSixthScript :
    ∃ l : List Code.Op, Code.legal l ∧ l.length ≤ 6717 ∧ Code.request l = hundredFifthEntry := by
  obtain ⟨l,h,e⟩ := Code.hasR105.padScript (d:=6717) (Nat.le_refl _)
  obtain ⟨a,b⟩ := memWords.mp h
  exact ⟨l,b,Nat.le_of_eq a,e⟩

theorem hundredSixthWidth : hundredFifthEntry < Code.width :=
  Code.hasR105.funded (by decide)

/-- The state count and input length share one budget. For every admissible
machine and input in it, a low bit answers the unbounded halting question. -/
theorem hundredSixthDecodes {p : Job} (h : p.valid) (c : p.cost ≤ hundredFifthEntry) :
    hundredSixthEntry.testBit (address p) = true ↔ Stops p := by
  unfold hundredSixthEntry
  exact settles h (Nat.lt_of_le_of_lt c hundredSixthWidth)

theorem hundredSixthStable {r} (u : finish Code.width ≤ r)
    {p : Job} (h : p.valid) (c : p.cost ≤ hundredFifthEntry) :
    (output r).testBit (address p) = hundredSixthEntry.testBit (address p) := by
  have a := solves h (Nat.lt_of_le_of_lt c hundredSixthWidth) u
  have b := hundredSixthDecodes h c
  exact Bool.eq_iff_iff.mpr (a.trans b.symm)

theorem hundredSixthFirst :
    Final Code.width (finish Code.width) ∧
      ∀ r, Final Code.width r → finish Code.width ≤ r :=
  ⟨cutoff.mp (Nat.le_refl _), fun _ => cutoff.mpr⟩

end
end TreeColors
