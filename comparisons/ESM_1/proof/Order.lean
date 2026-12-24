import Sixteen

namespace Sixteen
noncomputable section

def NUMBER_1 := A 1
def NUMBER_2 := A 2

theorem nextGreater (i : Nat) (lo : 1 ≤ i) (hi : i < 16) : A (i+1) > A i :=
  strict lo (Nat.lt_succ_self _) hi

theorem comparison : NUMBER_2 > NUMBER_1 :=
  strict (i := 1) (j := 2) (by decide) (by decide) (by decide)

end
end Sixteen

#check Sixteen.comparison
#print axioms Sixteen.comparison

namespace Sixteen
open TreeColors Canopy.Witness Fusion Fusion.Bridge Dovetail Dovetail.Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry medium scale
  Dovetail.Code.width

/-- A single pulse depth bounds the three applications at a common input. -/
theorem channelK : Source K 360 := by
  intro a b
  let s := openLab a b
  have x := here s Nat
  have a₀ := arrowReady.use (push s Nat)
  have u := Domain.num
  have a₁ := a₀.ap x (u.fn (u.fn u))
  have a₂ := a₁.ap x (u.fn u)
  have a₃ := a₂.ap x u
  have a₄ := u.lam u a₃
  exact a₄.weaken (n := 360) (by decide)

theorem populationBound : A 14 > repeatOp K (A 13) (A 13) := by
  rw [index13, index14]
  have h := Nat.le_of_lt room
  have p := (Path.begin hundredFourthEntry h).forward
    (usable channelK (by unfold stepLimit; decide)) hundredFourthEntry
  rw [Nat.zero_add] at p
  unfold hundredFifthEntry Fusion.amountOfMatter volume
  have r := pathBound p atScale h
  unfold Fusion.scale at r
  exact r


/-- Apply the fixed numerical function from the common bound to entry 14. -/
theorem requested : Knows.{0} (block (A 14)) 6790 := by
  rw [index14]
  exact app00 (hasF0.any home) (hasR105.any home)

theorem widthBound : Code.width > block (A 14) :=
  requested.funded (by decide)

theorem historyBound : A 15 ≥ 2^(2^(block (A 14))) := by
  rw [index15]
  have h : 256 ≤ A 14 := index14.symm ▸ hundredFifthLarge
  have hx := Nat.lt_trans (Nat.lt_of_lt_of_le (show 0 < 256 by decide) h) (blockRises h)
  unfold hundredSixthEntry
  exact coverageSize hx widthBound
end
end Sixteen

#print axioms Sixteen.populationBound
#print axioms Sixteen.historyBound

namespace Sixteen
open TreeColors Dovetail.Code ReturnLaw.Transfer
noncomputable section
attribute [local irreducible] hundredSixthEntry hundredSeventhEntry ReturnLaw.first

/-- One wire carrying the common iteration block already suffices. -/
theorem samplingBound {x : Nat} (hx : x < ReturnLaw.first) :
    A 16 ≥ 2^(block x) := by
  have wire := callNat (represent hasF0) (numeral x)
  have room := Summit.fixedRoom hundredSixthLarge firstBound
  have cost := Nat.lt_trans (by decide : 128 * 72 < 128 * 8726) room
  rw [index16]
  unfold hundredSeventhEntry
  exact priceAt wire (Nat.succ_le_of_lt (Nat.max_lt.mpr ⟨cost,hx⟩))

theorem lastComparison : A 16 ≥ 2^(block (A 15)) := by
  apply samplingBound
  rw [index15]
  exact firstLarger

end
end Sixteen

#print axioms Sixteen.lastComparison

