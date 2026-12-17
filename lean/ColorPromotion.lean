import ColorScaleUp

namespace TreeColors
noncomputable section

namespace Coins
def run := Levels.control82 threshold Ports.run
end Coins

namespace Summit
open Levels

def rank82 : Rate := fun x => meter82 one x (rank81 x)

theorem floor82 : Track rank82 Coins.run :=
  track (sound82.valid (basic Coins.strict)) floor81

theorem higher82 : Higher rank81 rank82 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Coins.strict).grows h (rank81 x))
    (sound82.cover (basic Coins.strict).grows h _)

theorem beyond82 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank81) x < rank82 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Coins.strict).grows h (rank81 x))
    (sound82.cover (basic Coins.strict).grows h _)

theorem escape82 : Desk.Escapes Coins.run Ports.run := sound82.acts Coins.strict _
end Summit

def eightySecondEntry := Coins.run eightyFirstEntry

theorem Altitude.stage82 : Altitude.Clears 5 Coins.run :=
  Altitude.advance Altitude.stage81 (Summit.escape82)

namespace PlotScale
theorem eightySecondJump :
    repeatOp unit (Summit.count Summit.rank82 eightyFirstEntry) eightyFirstEntry < eightySecondEntry :=
  Summit.floor82 _ eightyFirstLarge _ (Nat.le_refl _)
end PlotScale

theorem eightySecondWins : eightyFirstEntry < eightySecondEntry :=
  Altitude.wins Altitude.stage82 eightyFirstLarge

theorem eightySecondWider : Altitude.Wider eightiethEntry eightyFirstEntry eightySecondEntry :=
  Altitude.wider Altitude.stage82 eightiethLarge eightyFirstWins

theorem eightySecondLarge : 256 ≤ eightySecondEntry :=
  Nat.le_trans eightyFirstLarge (Nat.le_of_lt eightySecondWins)

end
end TreeColors
