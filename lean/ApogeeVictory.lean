import ApogeeGrowth
import ColorWires

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

attribute [local irreducible] Exchanges.rounds Exchanges.checks Parity.depth Parity.width
  hundredFirstEntry hundredSecondEntry

theorem hundredSecondUpper {r} (g : Exchanges.legal r) (l : List Nat) :
    Exchanges.wires r l ≤ l.length*l.length/4 :=
  Exchanges.mantel g l

theorem hundredSecondSplit (l : List Nat) (h : l.Nodup) :
    ∃ r, Exchanges.legal r ∧ Exchanges.wires r l = l.length/2 * (l.length-l.length/2) := by
  rw [← Exchanges.middle]
  exact Exchanges.split l h

theorem hundredSecondFinite :
    ∃ l : List Nat, l.Nodup ∧ ∀ i, i ∈ l ↔ Exchanges.eligible i := Exchanges.listAll

theorem hundredSecondAttained :
    Exchanges.attainable Exchanges.eligible hundredSecondEntry ∧
    ∀ n, Exchanges.attainable Exchanges.eligible n → n ≤ hundredSecondEntry := by
  unfold hundredSecondEntry
  exact Exchanges.best

theorem hundredSecondExact {l : List Nat} (u : l.Nodup) (v : ∀ i, i ∈ l ↔ Exchanges.eligible i) :
    hundredSecondEntry = l.length*l.length/4 := by
  unfold hundredSecondEntry Exchanges.total
  exact Exchanges.optimal u v

theorem hundredSecondTranslation {n p} (a : Parity.pool n p) :
    Exchanges.valid (18*n) p := Exchanges.translation a

theorem hundredSecondRounds : 18 * Parity.depth + 18 ≤ Exchanges.rounds := Exchanges.allowance

theorem hundredSecondEligible : ∀ i, i ≤ Apogee.limit hundredFirstEntry → Exchanges.eligible i := by
  have pos (a m : Nat) (v : 256 ≤ a) (e : a = 2^m) : 0 < m := by
    cases m with
    | zero => rw [e] at v; contradiction
    | succ k => exact Nat.zero_lt_succ k
  have b := pos _ _ hundredFirstLarge hundredFirstCount
  rw [hundredFirstCount]
  exact Exchanges.among Apogee.authorized b

namespace Summit

def rank102 := Apogee.tune (step (count rank101))

theorem doubleRow102 {x} (h : 256 ≤ x) : 2*step (count rank101) x < rank102 x :=
  Apogee.swift _ (Chime.rowSpeed rank101) _ h

theorem beyond102 {x} (h : 256 ≤ x) : step (count rank101) x < rank102 x := by
  have := doubleRow102 h
  omega

theorem higher102 : Higher rank101 rank102 := by
  intro x h
  have := doubleRow102 h
  have := indexUnder rank101 h
  omega

theorem extra102 {x i} (h : 256 ≤ x) (u : i < step (count rank101) x) :
    2 * Apogee.part i (step (count rank101)) x < rank102 x :=
  Apogee.ahead (Chime.rowSpeed rank101) h u

theorem cables102 {x} (w : fits x hundredFirstEntry) :
    Exchanges.quarter (2^(step (count rank102) x)+2) ≤ hundredSecondEntry := by
  unfold hundredSecondEntry
  apply Exchanges.certified
  intro i b
  exact hundredSecondEligible i (Nat.le_trans (Nat.le_of_lt_succ b) (Apogee.measure w))

theorem cutRise (m : Nat) : m < Exchanges.quarter (m+2) := by
  unfold Exchanges.quarter
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [show (m+2)*(m+2) = (m+1)*4+m*m by grind]
  exact Nat.le_add_right _ _

theorem measured102 {x} (w : fits x hundredFirstEntry) :
    2^(step (count rank102) x) < hundredSecondEntry :=
  Nat.lt_of_lt_of_le (cutRise _) (cables102 w)

theorem transfer102 {x} (w : fits x hundredFirstEntry) :
    fits (step (count rank102) x) hundredSecondEntry ∧
    step (count rank102) x < hundredSecondEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured102 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank102 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem hundredSecondJump :
    repeatOp unit (Summit.count Summit.rank102 hundredFirstEntry) hundredFirstEntry < hundredSecondEntry :=
  (Summit.transfer102 ⟨hundredFirstLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredSecondWins : hundredFirstEntry < hundredSecondEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredFirstLarge))
    (Fresh.single hundredFirstLarge PlotScale.hundredSecondJump)

theorem hundredSecondWider : Altitude.Wider hundredthEntry hundredFirstEntry hundredSecondEntry :=
  Fresh.shift hundredthLarge hundredFirstWins (Fresh.single hundredFirstLarge PlotScale.hundredSecondJump)

theorem hundredSecondLarge : 256 ≤ hundredSecondEntry :=
  Nat.le_trans hundredFirstLarge (Nat.le_of_lt hundredSecondWins)

end
end TreeColors
