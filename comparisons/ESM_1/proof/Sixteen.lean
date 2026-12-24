import Experiments

/-!
# Enormous Finite Numbers in Lean

The sixteen entries are indexed from one. The endpoint definitions call
their own constructors. The proof imports supply the local comparisons.
-/
namespace Sixteen
open TreeColors TreeColors.PlotScale TreeColors.ArrowRows
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A closed, one-based catalogue. Zero is the default outside the range. -/
def data : List Nat :=
  [0, ninetySecondEntry,
   ninetyThirdEntry,
   ninetyFourthEntry,
   ninetyFifthEntry,
   ninetySixthEntry,
   ninetySeventhEntry,
   ninetyEighthEntry,
   ninetyNinthEntry,
   hundredthEntry,
   hundredFirstEntry,
   hundredSecondEntry,
   hundredThirdEntry,
   hundredFourthEntry,
   hundredFifthEntry,
   hundredSixthEntry,
   hundredSeventhEntry]

def A (i : Nat) := data[i]?.getD 0

theorem found {i v : Nat} (h : data[i]? = some v) : A i = v := by
  unfold A
  rw [h]
  rfl

theorem index1 : A 1 = ninetySecondEntry := found (by unfold data; rfl)
theorem index2 : A 2 = ninetyThirdEntry := found (by unfold data; rfl)
theorem index3 : A 3 = ninetyFourthEntry := found (by unfold data; rfl)
theorem index4 : A 4 = ninetyFifthEntry := found (by unfold data; rfl)
theorem index5 : A 5 = ninetySixthEntry := found (by unfold data; rfl)
theorem index6 : A 6 = ninetySeventhEntry := found (by unfold data; rfl)
theorem index7 : A 7 = ninetyEighthEntry := found (by unfold data; rfl)
theorem index8 : A 8 = ninetyNinthEntry := found (by unfold data; rfl)
theorem index9 : A 9 = hundredthEntry := found (by unfold data; rfl)
theorem index10 : A 10 = hundredFirstEntry := found (by unfold data; rfl)
theorem index11 : A 11 = hundredSecondEntry := found (by unfold data; rfl)
theorem index12 : A 12 = hundredThirdEntry := found (by unfold data; rfl)
theorem index13 : A 13 = hundredFourthEntry := found (by unfold data; rfl)
theorem index14 : A 14 = hundredFifthEntry := found (by unfold data; rfl)
theorem index15 : A 15 = hundredSixthEntry := found (by unfold data; rfl)
theorem index16 : A 16 = hundredSeventhEntry := found (by unfold data; rfl)

/-- One iteration block of the diagonal arrow function. -/
def block (x : Nat) := repeatOp unit x x

theorem blockRises {x : Nat} (hx : 256 ≤ x) : x < block x :=
  steps (by omega) (by omega)

theorem blockFits {x k : Nat} (w : fits x (Kinetic.pulse k)) (hk : 4 ≤ k) :
    256 ≤ block x ∧ block x < Kinetic.pulse (k+2) := by
  have t := (Altitude.regular 0).1 x (Nat.le_trans (by decide : 4 ≤ 256) w.1)
  have lower : block x ≤ step (Altitude.scale 0) x :=
    reps ⟨w.1,Nat.le_refl _⟩ (Nat.le_of_lt t)
  have hi := Nat.lt_of_lt_of_le (Kinetic.upperBulbs 0 x)
    (Kinetic.window hk (Nat.zero_le _) w.2)
  exact ⟨Nat.le_trans w.1 (Nat.le_of_lt (blockRises w.1)),
    Nat.lt_of_le_of_lt lower (Nat.lt_trans Nat.lt_two_pow_self hi)⟩

theorem pulseBound {x : Nat} (hx : 256 ≤ x) (h : x < Kinetic.pulse 4) (i : Nat) :
    let n := repeatOp block i x
    256 ≤ n ∧ n < Kinetic.pulse (4+2*i) := by
  induction i with
  | zero =>
    exact ⟨hx, h⟩
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact blockFits ⟨ih.1,Nat.le_of_lt ih.2⟩ (by omega)

theorem bigStart {n : Nat} (h : 8 ≤ n) : 256 ≤ 2^n :=
  Nat.le_trans (by decide : 256 ≤ 2^8) (Nat.pow_le_pow_right (by decide) h)

theorem lamp : repeatOp block 30 (2^(2^64)) < A 1 := by
  rw [index1]
  exact (pulseBound (bigStart (by decide : 8 ≤ 2^64)) Kinetic.energy 30).2

theorem shorten {x y : Nat} {r : Rate} (hx : 256 ≤ x)
    (jump : repeatOp unit (Summit.count r x) x < y) :
    block x < y := by
  have t := (Altitude.regular (r x)).1 x (by omega)
  exact Nat.lt_of_le_of_lt (reps ⟨hx,Nat.le_refl _⟩ (Nat.le_of_lt t)) jump

attribute [local irreducible] ninetySecondEntry ninetyThirdEntry ninetyFourthEntry ninetyFifthEntry ninetySixthEntry ninetySeventhEntry ninetyEighthEntry ninetyNinthEntry hundredthEntry hundredFirstEntry hundredSecondEntry hundredThirdEntry hundredFourthEntry hundredFifthEntry hundredSixthEntry hundredSeventhEntry

/-- The local lemmas share a conclusion despite their different inputs. -/
theorem adjacent (i : Nat) (lo : 1 ≤ i) (hi : i < 16) :
    256 ≤ A i ∧ block (A i) < A (i+1) := by
  match i with
  | 0 => omega
  | 1 =>
    rw [index1, show 1+1 = 2 from rfl, index2]
    exact ⟨ninetySecondLarge, shorten ninetySecondLarge PlotScale.ninetyThirdJump⟩
  | 2 =>
    rw [index2, show 2+1 = 3 from rfl, index3]
    exact ⟨ninetyThirdLarge, shorten ninetyThirdLarge PlotScale.ninetyFourthJump⟩
  | 3 =>
    rw [index3, show 3+1 = 4 from rfl, index4]
    exact ⟨ninetyFourthLarge, shorten ninetyFourthLarge PlotScale.ninetyFifthJump⟩
  | 4 =>
    rw [index4, show 4+1 = 5 from rfl, index5]
    exact ⟨ninetyFifthLarge, shorten ninetyFifthLarge PlotScale.ninetySixthJump⟩
  | 5 =>
    rw [index5, show 5+1 = 6 from rfl, index6]
    exact ⟨ninetySixthLarge, shorten ninetySixthLarge PlotScale.ninetySeventhJump⟩
  | 6 =>
    rw [index6, show 6+1 = 7 from rfl, index7]
    exact ⟨ninetySeventhLarge, shorten ninetySeventhLarge PlotScale.ninetyEighthJump⟩
  | 7 =>
    rw [index7, show 7+1 = 8 from rfl, index8]
    exact ⟨ninetyEighthLarge, shorten ninetyEighthLarge PlotScale.ninetyNinthJump⟩
  | 8 =>
    rw [index8, show 8+1 = 9 from rfl, index9]
    exact ⟨ninetyNinthLarge, shorten ninetyNinthLarge PlotScale.hundredthJump⟩
  | 9 =>
    rw [index9, show 9+1 = 10 from rfl, index10]
    exact ⟨hundredthLarge, shorten hundredthLarge PlotScale.hundredFirstJump⟩
  | 10 =>
    rw [index10, show 10+1 = 11 from rfl, index11]
    exact ⟨hundredFirstLarge, shorten hundredFirstLarge PlotScale.hundredSecondJump⟩
  | 11 =>
    rw [index11, show 11+1 = 12 from rfl, index12]
    exact ⟨hundredSecondLarge, shorten hundredSecondLarge PlotScale.hundredThirdJump⟩
  | 12 =>
    rw [index12, show 12+1 = 13 from rfl, index13]
    exact ⟨hundredThirdLarge, shorten hundredThirdLarge PlotScale.hundredFourthJump⟩
  | 13 =>
    rw [index13, show 13+1 = 14 from rfl, index14]
    exact ⟨hundredFourthLarge, shorten hundredFourthLarge PlotScale.hundredFifthJump⟩
  | 14 =>
    rw [index14, show 14+1 = 15 from rfl, index15]
    exact ⟨hundredFifthLarge, shorten hundredFifthLarge PlotScale.hundredSixthJump⟩
  | 15 =>
    rw [index15, show 15+1 = 16 from rfl, index16]
    exact ⟨hundredSixthLarge, shorten hundredSixthLarge PlotScale.hundredSeventhJump⟩
  | _+16 => omega

theorem strict {i j : Nat} (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 16) :
    A i < A j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have q := adjacent j (by omega) (by omega)
    have e := Nat.lt_trans (blockRises q.1) q.2
    by_cases f : i = j
    · subst i
      exact e
    exact Nat.lt_trans (ih (by omega) (by omega)) e

theorem terminal : A 16 = ReturnLaw.survey ReturnLaw.first := by
  rw [index16]
  unfold hundredSeventhEntry
  rfl

end
end Sixteen

#print axioms Sixteen.lamp
#print axioms Sixteen.adjacent
#print axioms Sixteen.strict
#print axioms Sixteen.terminal
