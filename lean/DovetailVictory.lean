import DovetailRulers

namespace TreeColors
open ArrowRows Dovetail
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Summit.rank106 Code.width Dovetail.finish

theorem coverageSize {x n : Nat} (h : 0 < x) (e : x < n) :
    2^(2^x) ≤ Dovetail.record n := by
  have u := Nat.lt_of_lt_of_le e (width_le n)
  unfold Dovetail.record
  generalize finish n = t at *
  cases t with
  | zero => exact False.elim (Nat.not_lt_zero _ u)
  | succ t =>
    have z := Nat.le_of_lt_succ u
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) z)) (mammoth (Nat.lt_of_lt_of_le h z))

namespace Summit

theorem window106 {f : Rate} {x n : Nat} (h : x ≤ n) : f x ≤ Fusion.upper f n :=
  Fusion.scanned (Nat.lt_succ_of_le h)

theorem allotted106 {x} (h : x ≤ hundredFifthEntry) :
    step (count rank106) x < Code.width := by
  have ceiling := Code.hasWindow.funded (by decide)
  exact Nat.lt_of_le_of_lt (window106 h) ceiling

theorem measured106 {x} (w : fits x hundredFifthEntry) :
    2^(2^(step (count rank106) x)) ≤ hundredSixthEntry := by
  have h : 0 < step (count rank106) x :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (rowDoubles rank106 w.1)
  unfold hundredSixthEntry
  exact coverageSize h (allotted106 w.2)

theorem transfer106 {x} (w : fits x hundredFifthEntry) :
    fits (step (count rank106) x) hundredSixthEntry ∧
    step (count rank106) x < hundredSixthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (measured106 w))
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank106 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale

theorem hundredSixthJump :
    repeatOp unit (Summit.count Summit.rank106 hundredFifthEntry) hundredFifthEntry <
      hundredSixthEntry :=
  (Summit.transfer106 ⟨hundredFifthLarge,Nat.le_refl _⟩).2

end PlotScale

theorem hundredSixthWins : hundredFifthEntry < hundredSixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredFifthLarge))
    (Fresh.single hundredFifthLarge PlotScale.hundredSixthJump)

theorem hundredSixthWider : Altitude.Wider hundredFourthEntry hundredFifthEntry hundredSixthEntry :=
  Fresh.shift hundredFourthLarge hundredFifthWins
    (Fresh.single hundredFifthLarge PlotScale.hundredSixthJump)

theorem hundredSixthLarge : 256 ≤ hundredSixthEntry :=
  Nat.le_trans hundredFifthLarge (Nat.le_of_lt hundredSixthWins)

end
end TreeColors
