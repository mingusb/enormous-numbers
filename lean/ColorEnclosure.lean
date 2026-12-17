import ColorLadders

namespace TreeColors
noncomputable section

namespace Pasture
def run := Levels.control83 price Coins.run
end Pasture

namespace Summit
open Levels

def rank83 : Rate := fun x => meter83 one x (rank82 x)

theorem floor83 : Track rank83 Pasture.run :=
  track (sound83.valid (basic Pasture.strict)) floor82

theorem higher83 : Higher rank82 rank83 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Pasture.strict).grows h (rank82 x))
    (sound83.cover (basic Pasture.strict).grows h _)

theorem beyond83 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank82) x < rank83 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Pasture.strict).grows h (rank82 x))
    (sound83.cover (basic Pasture.strict).grows h _)

theorem escape83 : Desk.Escapes Pasture.run Coins.run := sound83.acts Pasture.strict _
end Summit

def eightyThirdEntry := Pasture.run eightySecondEntry

theorem Altitude.stage83 : Altitude.Clears 6 Pasture.run :=
  Altitude.advance Altitude.stage82 (Summit.escape83)

namespace PlotScale
theorem eightyThirdJump :
    repeatOp unit (Summit.count Summit.rank83 eightySecondEntry) eightySecondEntry < eightyThirdEntry :=
  Summit.floor83 _ eightySecondLarge _ (Nat.le_refl _)
end PlotScale

theorem eightyThirdWins : eightySecondEntry < eightyThirdEntry :=
  Altitude.wins Altitude.stage83 eightySecondLarge

theorem eightyThirdWider : Altitude.Wider eightyFirstEntry eightySecondEntry eightyThirdEntry :=
  Altitude.wider Altitude.stage83 eightyFirstLarge eightySecondWins

theorem eightyThirdLarge : 256 ≤ eightyThirdEntry :=
  Nat.le_trans eightySecondLarge (Nat.le_of_lt eightyThirdWins)

end
end TreeColors
