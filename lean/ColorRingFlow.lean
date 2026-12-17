import ColorMargins

namespace TreeColors
noncomputable section

namespace Freight
def run := Levels.control84 price Pasture.run
end Freight

namespace Summit
open Levels

def rank84 : Rate := fun x => meter84 one x (rank83 x)

theorem floor84 : Track rank84 Freight.run :=
  track (sound84.valid (basic Freight.strict)) floor83

theorem higher84 : Higher rank83 rank84 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Freight.strict).grows h (rank83 x))
    (sound84.cover (basic Freight.strict).grows h _)

theorem beyond84 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank83) x < rank84 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Freight.strict).grows h (rank83 x))
    (sound84.cover (basic Freight.strict).grows h _)

theorem escape84 : Desk.Escapes Freight.run Pasture.run := sound84.acts Freight.strict _
end Summit

def eightyFourthEntry := Freight.run eightyThirdEntry

theorem Altitude.stage84 : Altitude.Clears 7 Freight.run :=
  Altitude.advance Altitude.stage83 (Summit.escape84)

namespace PlotScale
theorem eightyFourthJump :
    repeatOp unit (Summit.count Summit.rank84 eightyThirdEntry) eightyThirdEntry < eightyFourthEntry :=
  Summit.floor84 _ eightyThirdLarge _ (Nat.le_refl _)
end PlotScale

theorem eightyFourthWins : eightyThirdEntry < eightyFourthEntry :=
  Altitude.wins Altitude.stage84 eightyThirdLarge

theorem eightyFourthWider : Altitude.Wider eightySecondEntry eightyThirdEntry eightyFourthEntry :=
  Altitude.wider Altitude.stage84 eightySecondLarge eightyThirdWins

theorem eightyFourthLarge : 256 ≤ eightyFourthEntry :=
  Nat.le_trans eightyThirdLarge (Nat.le_of_lt eightyFourthWins)

end
end TreeColors
