import RayoBound
import TreeNumber

/- The formula for Friedman's maximum fits the strict symbol limit
   of the Big Number Duel in the same fixed set structure. -/
namespace BenchmarkOrder
open Completion.Protection.Direct.Compact.Certification
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 600

def encode : Descriptive.SetFormula → RayoForm
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .neg p => .neg (encode p)
  | .conj p q => .conj (encode p) (encode q)
  | .ex p => .ex (encode p)

theorem roundtrip (p : Descriptive.SetFormula) : RayoBound.translate (encode p) = p := by
  induction p <;> simp_all only [RayoBound.translate, encode]

theorem symbolCount : symbols (encode TreeNumber.top) = 44406 := by decide +kernel
#print axioms symbolCount

theorem aboveTree {n : ℕ} (h : TreeNumber.IsTREE3 n) : rayoBits > n := by
  apply rayoBitsLeast.1
  refine ⟨encode TreeNumber.top, ⟨by decide +kernel, ?_⟩, ?_⟩
  · intro i
    rw [← RayoBound.freeVars, roundtrip]
    constructor
    · intro hi
      have cap := TreeNumber.occ hi
      rw [TreeNumber.one] at cap
      omega
    · rintro rfl
      exact Or.inl (Or.inl rfl)
  · change setNames (encode TreeNumber.top) n
    have same (a : Assignment) : satisfiesSet (encode TreeNumber.top) a ↔
        Descriptive.satisfiesSet TreeNumber.top a := by
      rw [← RayoBound.truth, roundtrip]
    refine ⟨⟨fun _ => Descriptive.zfNumeral n, RayoBound.numeral n,
      (same _).mpr ((TreeNumber.meaning _).mpr ⟨n,rfl,h⟩)⟩, ?_⟩
    intro a holds
    obtain ⟨m,hm,u⟩ := (TreeNumber.meaning a).mp ((same a).mp holds)
    have eq : m = n := Nat.le_antisymm (h.2 m u.1) (u.2 n h.1)
    exact hm.trans ((congrArg Descriptive.zfNumeral eq).trans (RayoBound.numeral n))

#print axioms aboveTree
end BenchmarkOrder
