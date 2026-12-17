import ChimeCosts

namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetyFourthOptimal :
    Harmonics.score Harmonics.bank ninetyFourthEntry ∧
    ∀ j, Harmonics.score Harmonics.bank j → ninetyFourthEntry ≤ j :=
  Harmonics.minimum

theorem ninetyFourthSolo (d) :
    Harmonics.order (fun p => p = Harmonics.pulse d) = d + 1 ∧
    Harmonics.order (fun p => p = Harmonics.train d) = d + 1 :=
  Harmonics.singles d

theorem ninetyFourthPair (d) : Harmonics.order (Harmonics.duo d) = 2 * (d+1) :=
  Harmonics.duetExact d

theorem ninetyFourthTranslation : FlatTables.selected = Census.panel := FlatTables.selection

theorem ninetyFourthIdentification (n) : FlatTables.maximum n ↔ ninetyThirdEntry = n :=
  FlatTables.decides n

theorem ninetyFourthClock (p) : (∃ M, Harmonics.traceOf M p) ↔ Kinetic.pulse = p :=
  Harmonics.traceExactly p

theorem ninetyFourthResponses :
    Harmonics.bank (Harmonics.pulse Chime.delay) ∧ Harmonics.bank (Harmonics.train Chime.delay) :=
  Harmonics.twoDelays

theorem ninetyFourthDelay : 2 * (Chime.delay+1) ≤ ninetyFourthEntry :=
  Harmonics.periodCost

namespace Summit

def rank94 := Chime.second (step (count rank93))

theorem doubleRow94 {x} (h : 256 ≤ x) : 2*step (count rank93) x < rank94 x :=
  Chime.secondRises _ (Chime.rowSpeed rank93) _ h

theorem beyond94 {x} (h : 256 ≤ x) : step (count rank93) x < rank94 x := by
  have := doubleRow94 h
  omega

theorem higher94 : Higher rank93 rank94 := by
  intro x h
  have := doubleRow94 h
  have := indexUnder rank93 h
  omega

theorem measured94 {x} (w : fits x ninetyThirdEntry) :
    2^(step (count rank94) x) < Chime.delay := Chime.winsAt w

theorem transfer94 {x} (w : fits x ninetyThirdEntry) :
    fits (step (count rank94) x) ninetyFourthEntry ∧
    step (count rank94) x < ninetyFourthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured94 w)
  have h := ninetyFourthDelay
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank94 w.1)
  have y : step (count rank94) x < ninetyFourthEntry := by omega
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt y⟩,y⟩

end Summit

namespace PlotScale
theorem ninetyFourthJump :
    repeatOp unit (Summit.count Summit.rank94 ninetyThirdEntry) ninetyThirdEntry < ninetyFourthEntry :=
  (Summit.transfer94 ⟨ninetyThirdLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyFourthWins : ninetyThirdEntry < ninetyFourthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyThirdLarge))
    (Fresh.single ninetyThirdLarge PlotScale.ninetyFourthJump)

theorem ninetyFourthWider : Altitude.Wider ninetySecondEntry ninetyThirdEntry ninetyFourthEntry :=
  Fresh.shift ninetySecondLarge ninetyThirdWins (Fresh.single ninetyThirdLarge PlotScale.ninetyFourthJump)

theorem ninetyFourthLarge : 256 ≤ ninetyFourthEntry :=
  Nat.le_trans ninetyThirdLarge (Nat.le_of_lt ninetyFourthWins)

end
end TreeColors
