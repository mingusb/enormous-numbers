import RankRayoModel
import Naming

/-! The strict symbol cutoff of the Big Number Duel, interpreted in
    the same ZFSet.{0} as the bounded-rank names in the paper. -/
namespace RayoBound
open Completion.Protection.Direct.Compact.Certification
set_option exponentiation.threshold 600

def translate : RayoForm → Descriptive.SetFormula
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)
  | .ex p => .ex (translate p)

theorem cost (p : RayoForm) : Descriptive.qr (translate p) ≤ symbols p := by
  induction p <;> simp only [translate, Descriptive.qr, symbols] <;> omega

theorem freeVars (p : RayoForm) (i : ℕ) :
    Descriptive.occurs (translate p) i ↔ occurs p i := by
  induction p generalizing i <;> simp_all only [Descriptive.occurs, translate, occurs]

theorem truth (p : RayoForm) (ρ : Assignment) :
    Descriptive.satisfiesSet (translate p) ρ ↔ satisfiesSet p ρ := by
  induction p generalizing ρ with
  | mem | eq => simp [translate, Descriptive.satisfiesSet, satisfiesSet]
  | neg p ih => exact not_congr (ih ρ)
  | conj p q ih iq => exact and_congr (ih ρ) (iq ρ)
  | ex p ih =>
    rw [translate, Descriptive.satisfiesSet, satisfiesSet]
    exact exists_congr fun v => ih (bindSet v ρ)

theorem numeral (n : ℕ) : Descriptive.zfNumeral n = zfNumeral n := by
  induction n <;> simp_all [Descriptive.zfNumeral, zfNumeral]

theorem compared : rayoBits ≤ Enormous.rankLimit := by
  apply rayoBitsLeast.2
  rintro n ⟨p, ⟨len, free⟩, names⟩
  change setNames p n at names
  apply Descriptive.bounds Enormous.Dmax
  refine ⟨translate p, lt_of_le_of_lt (cost p) (lt_trans len
    (by decide +kernel : 10^100 < Enormous.Dmax)), fun i =>
    (freeVars p i).trans (free i), ?_⟩
  obtain ⟨⟨ρ, e, holds⟩, uniq⟩ := names
  exact ⟨⟨ρ,e.trans (numeral n).symm,(truth p ρ).mpr holds⟩,
    fun σ h => (uniq σ ((truth p σ).mp h)).trans (numeral n).symm⟩

theorem allSixteen (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 16) : rayoBits < Sixteen.A i :=
  lt_of_le_of_lt compared (lt_trans Nat.lt_two_pow_self
    (lt_trans Nat.lt_two_pow_self (lt_trans Nat.lt_two_pow_self (Enormous.allSizes i lo hi))))

#print axioms compared
#print axioms allSixteen
end RayoBound
