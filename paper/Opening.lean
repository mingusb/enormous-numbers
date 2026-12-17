import Check
import Mathlib.Data.Rat.Cast.Order

/-!
# The ratio bound on the first page of Enormous finite numbers in Lean

The general arrow comparison works for every exponent, including zero.
Here the symbol budget admits a name for eight, so the cutoff drops out.
The benchmark model and the records are imported from the verified bundle.
-/

namespace Completion.Protection.Direct.Compact.Certification
variable {n : ℕ}
def impliesF (p q : RayoForm) : RayoForm := .neg (.conj p (.neg q))
def orF (p q : RayoForm) : RayoForm := .neg (.conj (.neg p) (.neg q))
def iffF (p q : RayoForm) : RayoForm := .conj (impliesF p q) (impliesF q p)
def allF (p : RayoForm) : RayoForm := .neg (.ex (.neg p))

lemma truthImplies (p q : RayoForm) (ρ : Assignment) :
    satisfiesSet (impliesF p q) ρ ↔ (satisfiesSet p ρ → satisfiesSet q ρ) := by
  simp [impliesF,satisfiesSet]

lemma truthOr (p q : RayoForm) (ρ : Assignment) :
    satisfiesSet (orF p q) ρ ↔ (satisfiesSet p ρ ∨ satisfiesSet q ρ) := by
  simp only [orF,satisfiesSet]; tauto

lemma truthIff (p q : RayoForm) (ρ : Assignment) :
    satisfiesSet (iffF p q) ρ ↔ (satisfiesSet p ρ ↔ satisfiesSet q ρ) := by
  simp only [iffF,satisfiesSet,truthImplies]; tauto

lemma truthAll (p : RayoForm) (ρ : Assignment) :
    satisfiesSet (allF p) ρ ↔ ∀ v, satisfiesSet p (bindSet v ρ) := by
  simp [allF,satisfiesSet]

lemma freeImplies (p q : RayoForm) (i : ℕ) :
    occurs (impliesF p q) i ↔ occurs p i ∨ occurs q i := by rfl

lemma freeIff (p q : RayoForm) (i : ℕ) :
    occurs (iffF p q) i ↔ occurs p i ∨ occurs q i := by
  simp only [iffF,occurs,freeImplies]; tauto

lemma freeAll (p : RayoForm) (i : ℕ) : occurs (allF p) i ↔ occurs p (i+1) := by rfl

lemma freeOr (p q : RayoForm) (i : ℕ) :
    occurs (orF p q) i ↔ occurs p i ∨ occurs q i := by rfl

lemma costAll (p : RayoForm) : symbols (allF p) = symbols p + 10 := by
  simp [allF,symbols]

lemma costImplies (p q : RayoForm) :
    symbols (impliesF p q) = symbols p + symbols q + 9 := by
  simp only [impliesF,symbols];omega

def nextSet (x y : ℕ) : RayoForm :=
  allF (iffF (.mem 0 (y+1)) (orF (.eq 0 (x+1)) (.mem 0 (x+1))))

theorem truthNextSet (x y : ℕ) (ρ : Assignment) :
    satisfiesSet (nextSet x y) ρ ↔ ρ y = insert (ρ x) (ρ x) := by
  simp only [nextSet,truthAll,truthIff,truthOr,satisfiesSet,bindSet]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_insert_iff]; exact h z
  intro h z
  rw [h,ZFSet.mem_insert_iff]

theorem truthEmpty (ρ : Assignment) : satisfiesSet emptyFormula ρ ↔ ρ 0 = ∅ := by
  change (¬ ∃ v, v ∈ ρ 0) ↔ _
  exact not_exists.trans (ZFSet.eq_empty _).symm

lemma freeNext (x y i : ℕ) : occurs (nextSet x y) i ↔ i=x ∨ i=y := by
  simp only [nextSet,freeAll,freeIff,freeOr,occurs];omega

def numeralFormula : ℕ → RayoForm
  | 0 => emptyFormula
  | k+1 => .ex (.conj (numeralFormula k) (nextSet 0 1))

theorem numeralPrice (k : ℕ) :
    symbols (numeralFormula k) = 10 + (7+symbols (nextSet 0 1))*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [numeralFormula,symbols,symbols,ih,Nat.mul_succ]
    omega

theorem numeralFree (k i : ℕ) : occurs (numeralFormula k) i ↔ i=0 := by
  induction k generalizing i with
  | zero => simp [numeralFormula,emptyFormula,occurs]
  | succ k ih => simp [numeralFormula,occurs,ih,freeNext]

theorem truthNumeral (k : ℕ) (ρ : Assignment) :
    satisfiesSet (numeralFormula k) ρ ↔ ρ 0 = zfNumeral k := by
  induction k generalizing ρ with
  | zero => exact truthEmpty ρ
  | succ k ih =>
    simp only [numeralFormula,satisfiesSet,ih,truthNextSet,bindSet,zfNumeral]
    simp

theorem namedNumeral (k : ℕ) (u : 10+(7+symbols (nextSet 0 1))*k < n) :
    namedUnder mathlibSets n k := by
  refine ⟨numeralFormula k,⟨by rwa [numeralPrice],numeralFree k⟩,?_⟩
  exact ⟨⟨fun _ => zfNumeral k,rfl,(truthNumeral _ _).mpr rfl⟩,fun ρ => (truthNumeral _ ρ).mp⟩


theorem eightBelowRayo : 8 < rayoBits :=
  rayoBitsLeast.1 _ (namedNumeral 8 (n:=10^100) (by decide +kernel))
end Completion.Protection.Direct.Compact.Certification

open Completion.Protection.Direct.Compact.Certification
namespace TreeColors.ArrowRows
private theorem dropAux {r : Nat} (h : 8 < r) : 256 < 2 ^ r ∧ seed r = 2 ^ r := by
  have b : 256 < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  exact ⟨b, Nat.max_eq_right (Nat.le_of_lt b)⟩
theorem aboveCutoff : 256 < 2 ^ rayoBits := (dropAux eightBelowRayo).1
theorem cutoffEliminated : seed rayoBits = 2 ^ rayoBits := (dropAux eightBelowRayo).2
theorem opening :
    step Y (2 ^ rayoBits) < seventySixthEntry ∧
    seventySixthEntry < seventySeventhEntry ∧ 0 < rayoBits := by
  have f : fits (2 ^ rayoBits) seventyFifthEntry :=
    ⟨Nat.le_of_lt aboveCutoff, Nat.le_trans GameComparison.exponential
        (Nat.le_of_lt Certificate.chain075)⟩
  exact ⟨(carry f deep PlotScale.seventySixthJump).2, seventySeventhWins,
    Nat.lt_trans (by decide : 0 < 8) eightBelowRayo⟩
private theorem ratios {a b c r : ℕ} (h : a < b ∧ b < c ∧ 0 < r) :
    (c : ℚ) / r > (b : ℚ) / r ∧ (b : ℚ) / r > 1 / (r : ℚ) * a := by
  obtain ⟨ab, bc, hr⟩ := h
  have rp : 0 < (r : ℚ) := by exact_mod_cast hr
  constructor
  · exact (div_lt_div_iff_of_pos_right rp).2 (by exact_mod_cast bc)
  rw [one_div, ← div_eq_inv_mul]
  exact (div_lt_div_iff_of_pos_right rp).2 (by exact_mod_cast ab)

open Certificate

theorem openingRatios :
    (latestValue : ℚ) / rayoBits > (previousValue : ℚ) / rayoBits ∧
    (previousValue : ℚ) / rayoBits > 1 / (rayoBits : ℚ) * (step Y (2 ^ rayoBits) : ℚ) :=
  ratios ⟨Nat.lt_trans opening.1 lastPair.1, lastPair.2, opening.2.2⟩

noncomputable def printedRhs (r : ℕ) :=
  repeatOp (fun t : ℕ => arrows t (t - 2) t)
    (repeatOp (fun x : ℕ => repeatOp (fun t : ℕ => arrows t (t - 2) t) x x)
      (2 ^ r)
      (repeatOp (fun y : ℕ => repeatOp (fun t : ℕ => arrows t (t - 2) t)
          (arrows y (y - 2) y) y) (2 ^ r + 1) (2 ^ r)))
    (2 ^ r)

theorem printMatches (r : ℕ) : printedRhs r = step Y (2 ^ r) := rfl

theorem singleLineRatios :
    (latestValue : ℚ) / rayoBits > (previousValue : ℚ) / rayoBits ∧
    (previousValue : ℚ) / rayoBits > 1 / (rayoBits : ℚ) * (printedRhs rayoBits : ℚ) := by
  rw [printMatches]
  exact openingRatios

#print axioms singleLineRatios
#print axioms openingRatios
#print axioms cutoffEliminated
#print axioms opening
end TreeColors.ArrowRows
