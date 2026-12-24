import Naming
import Comparisons

/-! A depth bound with an iterated, variable quantifier budget. -/
namespace Enormous
open Classical Descriptive TreeColors Sixteen
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A larger color depth serves every formula at any smaller depth. -/
theorem compareDepth {d e : ℕ} (l : d ≤ e) : bound d ≤ mask e := by
  apply Nat.find_min' (bounded d)
  intro n p
  obtain ⟨q,r,free,names⟩ := p
  have h := depthBit (n:=n) (d:=e) ⟨q, Nat.lt_of_lt_of_le r l, free, names⟩
  exact Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self) h

theorem recursionBound {d e : ℕ} (l : d ≤ e) (t : ℕ) :
    repeatOp bound t d ≤ repeatOp mask t e := by
  induction t with
  | zero => exact l
  | succ t ih => exact compareDepth ih

theorem clockToFirst : Kinetic.pulse 7 ≤ Sixteen.A 1 := by
  rw [index1]
  exact Kinetic.charged (by decide : 7 ≤ 64)

theorem ample {x t : ℕ} (w : 2^(repeatOp mask t x) < Kinetic.pulse 5) :
    2^(2^(2^(repeatOp bound t x))) < Sixteen.A 1 := by
  have h := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0 < 2) (recursionBound (Nat.le_refl x) t)) w
  have u := Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) h) (Kinetic.gain 5)
  have v := Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) u) (Kinetic.gain 6)
  exact Nat.lt_of_lt_of_le v clockToFirst

def beatsRepeated (s : ℕ) : Prop := 2^(2^(2^(repeatOp bound s s))) < Sixteen.A 1

theorem beatAny {s : ℕ} (h : smallBudget s) : beatsRepeated s :=
  ample (x:=s) (t:=s) h

theorem repeated : beatsRepeated seed := beatAny Sixteen.manyIter

end
end Enormous
#print axioms Enormous.repeated

