import Standalone

/-! Comparison with the ordered tree game at catalogue entry 6.
    See LargeNumberGarden.lean for the separate Large Number Garden Number.
    This file uses the repository's
    original 107-entry numbering and exact maximum theorem. The paper's
    i-th number is the original (91 + i)-th entry. Lists start at zero. -/

namespace GardenNumber
open TreeColors TreeColors.StrictOrder

noncomputable def number : Nat := Garden.run fifthEntry

theorem exactMaximum :
    Peak (fun k => ∃ x, Avoid Garden.Fits (fun i => Garden.Allowed (fifthEntry+i)) k x)
      number := Garden.exactRun fifthEntry

theorem indexSix : values[5]'(by rw [count]; decide) = number := rfl

theorem belowFirst : number < Kinetic.capacitor := by
  have h := (allPairs (i:=5) (j:=91) (by rw [count]; decide)
    (by rw [count]; decide) (by decide)).1
  exact h

theorem allSixteen (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 16) :
    number < values[90+i]'(by rw [count]; omega) := by
  have h := (allPairs (i:=5) (j:=90+i) (by rw [count]; decide)
    (by rw [count]; omega) (by omega)).1
  exact h

#print axioms exactMaximum
#print axioms belowFirst
#print axioms allSixteen
end GardenNumber
