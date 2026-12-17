import RooksBoard
import CadenceCost

namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetyFifthMaximum :
    Rooks.placement (Rooks.board Rooks.challenges) ninetyFifthEntry ∧
    ∀ n, Rooks.placement (Rooks.board Rooks.challenges) n → n ≤ ninetyFifthEntry :=
  Rooks.best _

theorem ninetyFifthStaircase {d : Nat} {g : Rooks.Grid} {l : List Rooks.Grid}
    (u : g ∈ l) (h : ∀ i j, g i j ↔ d ≤ i+j) :
    d+1 ≤ Rooks.packing (Rooks.board l) := Rooks.staircase u h

theorem ninetyFifthRules :
    Rooks.checks.length = 63 ∧ Rooks.rounds = 992436543 ∧ Rooks.cost = 1363408 :=
  Rooks.dimensions

theorem ninetyFifthAllCircuits (n) :
    ∀ b ∈ Harmonics.rack n, Rooks.works b (256 + 128*n) := Rooks.allBoxes n

theorem ninetyFifthSignal :
    ∃ p k m, Harmonics.bank p ∧ Cadence.returns p k ∧ Cadence.firstCommon k m ∧
      ninetyFourthEntry ≤ k+m := Cadence.offsets

theorem ninetyFifthThreshold {p k m} (u : Harmonics.bank p) (v : Cadence.returns p k)
    (s : Cadence.firstCommon k m) :
    ∃ g ∈ Rooks.stock 2 Rooks.cost,
      ∀ i j, Rooks.win g (Rooks.start i j) ↔ Cadence.quota k m ≤ i+j := Rooks.charge u v s

theorem ninetyFifthSize :
    ∃ k m, ninetyFourthEntry ≤ k+m ∧ Cadence.quota k m+1 ≤ ninetyFifthEntry := Rooks.size

namespace Summit

def rank95 := Cadence.flight (step (count rank94))

theorem doubleRow95 {x} (h : 256 ≤ x) : 2*step (count rank94) x < rank95 x :=
  Cadence.takesOff _ (Chime.rowSpeed rank94) _ h

theorem beyond95 {x} (h : 256 ≤ x) : step (count rank94) x < rank95 x := by
  have := doubleRow95 h
  omega

theorem higher95 : Higher rank94 rank95 := by
  intro x h
  have := doubleRow95 h
  have := indexUnder rank94 h
  omega

theorem extra95 {x} (h : 256 ≤ x) :
    2 * Chime.advance (Cadence.sweep Chime.second) (step (count rank94)) x x < rank95 x :=
  Cadence.overtakes (Cadence.rises Chime.secondRises) (Chime.rowSpeed rank94) h

theorem measured95 {x} (w : fits x ninetyFourthEntry) :
    2^(step (count rank95) x) < ninetyFifthEntry := by
  obtain ⟨k,m,u,v⟩ := ninetyFifthSize
  have a := Cadence.newAt ⟨w.1,Nat.le_trans w.2 u⟩
  exact Nat.lt_trans a v

theorem transfer95 {x} (w : fits x ninetyFourthEntry) :
    fits (step (count rank95) x) ninetyFifthEntry ∧
    step (count rank95) x < ninetyFifthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured95 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank95 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩

end Summit

namespace PlotScale
theorem ninetyFifthJump :
    repeatOp unit (Summit.count Summit.rank95 ninetyFourthEntry) ninetyFourthEntry < ninetyFifthEntry :=
  (Summit.transfer95 ⟨ninetyFourthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyFifthWins : ninetyFourthEntry < ninetyFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyFourthLarge))
    (Fresh.single ninetyFourthLarge PlotScale.ninetyFifthJump)

theorem ninetyFifthWider : Altitude.Wider ninetyThirdEntry ninetyFourthEntry ninetyFifthEntry :=
  Fresh.shift ninetyThirdLarge ninetyFourthWins (Fresh.single ninetyFourthLarge PlotScale.ninetyFifthJump)

theorem ninetyFifthLarge : 256 ≤ ninetyFifthEntry :=
  Nat.le_trans ninetyFourthLarge (Nat.le_of_lt ninetyFifthWins)

end
end TreeColors
