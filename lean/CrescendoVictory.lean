import CrescendoGrowth
import ColorCaucus
import CaucusBlocks

namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

theorem hundredthUpper {v r l} (g : Caucus.graph r) (h : Caucus.family r v l) :
    l.length^3 ≤ 3^v.length :=
  Caucus.upper v g h

theorem hundredthExact (n) : Caucus.maximum (3*n) = 3^n := Caucus.exactMaximum n

theorem hundredthFinite (k) : ∃ l : List Caucus.Vote, ∀ p, Caucus.ballot k p → p ∈ l :=
  Caucus.finite k

theorem hundredthAttained :
    Caucus.size Caucus.population ∧ ∀ k, Caucus.size k → k ≤ Caucus.population :=
  Caucus.achieved

theorem hundredthFields : Caucus.fields.length = 363 := Caucus.fieldCount

theorem hundredthTranslation {n f} (h : Tickets.lit f n) : Caucus.represented (2*n) f :=
  Caucus.simulation h

theorem hundredthCommittees : hundredthEntry = 3^Caucus.population := hundredthExact _

attribute [local irreducible] Caucus.rounds Caucus.population ninetyNinthEntry hundredthEntry

namespace Summit

def rank100 := Crescendo.tune (step (count rank99))

theorem doubleRow100 {x} (h : 256 ≤ x) : 2*step (count rank99) x < rank100 x :=
  Crescendo.swift _ (Chime.rowSpeed rank99) _ h

theorem beyond100 {x} (h : 256 ≤ x) : step (count rank99) x < rank100 x := by
  have := doubleRow100 h
  omega

theorem higher100 : Higher rank99 rank100 := by
  intro x h
  have := doubleRow100 h
  have := indexUnder rank99 h
  omega

theorem extra100 {x i} (h : 256 ≤ x) (u : i < step (count rank99) x) :
    2 * Crescendo.part i (step (count rank99)) x < rank100 x :=
  Crescendo.ahead (Chime.rowSpeed rank99) h u

theorem voters100 {x} (w : fits x ninetyNinthEntry) :
    2^(step (count rank100) x) + 1 < Caucus.population := Crescendo.enrolled w

theorem voterBound {a m d : Nat} (h : a = 3^m) (u : d+1 < m) : 3^(d+1) < a := by
  rw [h]
  exact Nat.pow_lt_pow_right (by decide) u

theorem tally100 {x} (w : fits x ninetyNinthEntry) :
    3^(2^(step (count rank100) x) + 1) < hundredthEntry :=
  voterBound hundredthCommittees (voters100 w)

theorem countUnder (d : Nat) : d < 3^(d+1) :=
  Nat.lt_of_le_of_lt (Nat.le_succ d) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) _))

theorem measured100 {x} (w : fits x ninetyNinthEntry) :
    2^(step (count rank100) x) < hundredthEntry :=
  Nat.lt_trans (countUnder _) (tally100 w)

theorem transfer100 {x} (w : fits x ninetyNinthEntry) :
    fits (step (count rank100) x) hundredthEntry ∧
    step (count rank100) x < hundredthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured100 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank100 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem hundredthJump :
    repeatOp unit (Summit.count Summit.rank100 ninetyNinthEntry) ninetyNinthEntry < hundredthEntry :=
  (Summit.transfer100 ⟨ninetyNinthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredthWins : ninetyNinthEntry < hundredthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyNinthLarge))
    (Fresh.single ninetyNinthLarge PlotScale.hundredthJump)

theorem hundredthWider : Altitude.Wider ninetyEighthEntry ninetyNinthEntry hundredthEntry :=
  Fresh.shift ninetyEighthLarge ninetyNinthWins (Fresh.single ninetyNinthLarge PlotScale.hundredthJump)

theorem hundredthLarge : 256 ≤ hundredthEntry :=
  Nat.le_trans ninetyNinthLarge (Nat.le_of_lt hundredthWins)

end
end TreeColors
