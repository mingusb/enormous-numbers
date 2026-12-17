import SpectrumMeasure
import DistancesClique

namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetySixthPalette : (∃ c, Distances.proper Distances.pattern ninetySixthEntry c) ∧
    ∀ j c, Distances.proper Distances.pattern j c → ninetySixthEntry ≤ j := Distances.optimum

theorem ninetySixthWidth : Distances.columns.length = 92 := Distances.width

theorem ninetySixthFinite :
    ∃ k, ∀ d, Distances.rare Distances.pattern d → d < k := Distances.cut

theorem ninetySixthInterval {d}
    (u : ∀ i, 0 < i → i ≤ d → Distances.rare Distances.pattern i) :
    d < ninetySixthEntry := Distances.span u

theorem ninetySixthChecks {p} (h : p ∈ Rooks.checks) :
    Distances.captured p := Distances.capturedAll h

theorem ninetySixthForced {x y} (p : Rooks.board Rooks.challenges x y)
    (i) (d : i ≤ Spectrum.ceiling (x+1)) : Distances.rare Distances.pattern i :=
  Distances.forced p i d

theorem ninetySixthSize :
    ∃ n, ninetyFifthEntry ≤ n ∧ Spectrum.ceiling n < ninetySixthEntry := Distances.cost

namespace Summit

def rank96 := Spectrum.tide (step (count rank95))

theorem doubleRow96 {x} (h : 256 ≤ x) : 2*step (count rank95) x < rank96 x :=
  Spectrum.veryFast _ (Chime.rowSpeed rank95) _ h

theorem beyond96 {x} (h : 256 ≤ x) : step (count rank95) x < rank96 x := by
  have := doubleRow96 h
  omega

theorem higher96 : Higher rank95 rank96 := by
  intro x h
  have := doubleRow96 h
  have := indexUnder rank95 h
  omega

theorem extra96 {x i} (h : 256 ≤ x) (u : i < step (count rank95) x) :
    2 * Spectrum.stages (Spectrum.chorus Cadence.sweep) Cadence.flight i
      (step (count rank95)) x < rank96 x :=
  Spectrum.diagonal.more.gain Cadence.takesOff (Chime.rowSpeed rank95) h u

theorem measured96 {x} (w : fits x ninetyFifthEntry) :
    2^(step (count rank96) x) < ninetySixthEntry := by
  obtain ⟨n,u,v⟩ := ninetySixthSize
  exact Nat.lt_trans (Spectrum.measured ⟨w.1,Nat.le_trans w.2 u⟩) v

theorem transfer96 {x} (w : fits x ninetyFifthEntry) :
    fits (step (count rank96) x) ninetySixthEntry ∧
    step (count rank96) x < ninetySixthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured96 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank96 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem ninetySixthJump :
    repeatOp unit (Summit.count Summit.rank96 ninetyFifthEntry) ninetyFifthEntry < ninetySixthEntry :=
  (Summit.transfer96 ⟨ninetyFifthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetySixthWins : ninetyFifthEntry < ninetySixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyFifthLarge))
    (Fresh.single ninetyFifthLarge PlotScale.ninetySixthJump)

theorem ninetySixthWider : Altitude.Wider ninetyFourthEntry ninetyFifthEntry ninetySixthEntry :=
  Fresh.shift ninetyFourthLarge ninetyFifthWins (Fresh.single ninetyFifthLarge PlotScale.ninetySixthJump)

theorem ninetySixthLarge : 256 ≤ ninetySixthEntry :=
  Nat.le_trans ninetyFifthLarge (Nat.le_of_lt ninetySixthWins)

end
end TreeColors
