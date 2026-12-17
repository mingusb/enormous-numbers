import ColorCouncil

namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk Blueprints

def planned (f : Rate) (X : Engine) (p : Cmd) := (plan f p).act X
def indexed (f : Rate) (Y : Gauge) (p : Cmd) := (plan f p).read Y

def engine85 := assemble short (planned Freight.run engine84)
def gauge85 := assess short (indexed Freight.run gauge84)
def control85 := engine85 control84
def meter85 := gauge85 meter84

theorem plannedOK {X Y} (e : Improves X Y) (f p) :
    Improves (planned f X p) (indexed f Y p) :=
  (plan f p).builds.gives e

theorem imp85 : Improves engine85 gauge85 :=
  allEngines shortMenu (plannedOK imp84 Freight.run)

theorem sound85 : Sound control85 meter85 := imp85.preserves sound84
theorem faster85 : Outruns control85 control84 := imp85.outruns sound84
theorem taller85 : Taller meter85 meter84 := imp85.taller sound84

theorem everyPlan85 {U} (w : Lift U) (f : Rate) {n} (h : 256 ≤ n)
    (g : 0 < f n) {d t} (s : Writes Freight.run d [] t) (l : depth d ≤ f n+1)
    {p v} (z : depth p ≤ n)
    (q : Solves (t.act engine84 control84 U f) p n v) :
    v < control85 U f n := by
  rw [← reads s] at q
  exact beatsMember shortMenu (plannedOK imp84 Freight.run) sound84 w f h g (a:=d) l z q

theorem covers84Plan {U} (w : Lift U) (f : Rate) {n}
    (h : 256 ≤ n) (g : n ≤ f n) :
    canopy.act engine84 control84 U f n < control85 U f n :=
  everyPlan85 w f h (by omega) (includesCanopy _)
    (by change 3 ≤ f n+1;omega) (p:=.ask) (by change 1 ≤ n;omega) .ask

end Levels

namespace Slots
def run := Levels.control85 price Freight.run
end Slots

namespace Summit
open Levels

def rank85 : Rate := fun x => meter85 one x (rank84 x)

theorem floor85 : Track rank85 Slots.run :=
  track (sound85.valid (basic Slots.strict)) floor84

theorem higher85 : Higher rank84 rank85 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Slots.strict).grows h (rank84 x))
    (sound85.cover (basic Slots.strict).grows h _)

theorem beyond85 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank84) x < rank85 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Slots.strict).grows h (rank84 x))
    (sound85.cover (basic Slots.strict).grows h _)

theorem escape85 : Desk.Escapes Slots.run Freight.run := sound85.acts Slots.strict _
end Summit

def eightyFifthEntry := Slots.run eightyFourthEntry

theorem Altitude.stage85 : Altitude.Clears 8 Slots.run :=
  Altitude.advance Altitude.stage84 (Summit.escape85)

namespace PlotScale
theorem eightyFifthJump :
    repeatOp unit (Summit.count Summit.rank85 eightyFourthEntry) eightyFourthEntry < eightyFifthEntry :=
  Summit.floor85 _ eightyFourthLarge _ (Nat.le_refl _)
end PlotScale

theorem eightyFifthWins : eightyFourthEntry < eightyFifthEntry :=
  Altitude.wins Altitude.stage85 eightyFourthLarge

theorem eightyFifthWider : Altitude.Wider eightyThirdEntry eightyFourthEntry eightyFifthEntry :=
  Altitude.wider Altitude.stage85 eightyThirdLarge eightyFourthWins

theorem eightyFifthLarge : 256 ≤ eightyFifthEntry :=
  Nat.le_trans eightyFourthLarge (Nat.le_of_lt eightyFifthWins)

end
end TreeColors
