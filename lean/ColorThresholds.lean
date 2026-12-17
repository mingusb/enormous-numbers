import ColorTelescope

namespace TreeColors
noncomputable section
namespace Levels
open Summit Exchange Archives Desk Blueprints

def source87 : Source := fun U f => hub (directory U f)
  (catalogue (agenda engine85 control85) U f)

theorem older87 (U f x) : source87 U f (x*2) = directory U f x := base _ _ _

theorem access87 {U f d t} (e : Writes (directory U f) d [] t) (x) :
    source87 U f (address d x) = archive (directory U f) t x := by
  unfold source87
  rw [lookup]
  unfold catalogue
  change archive (directory U f) (plan (directory U f) d) x = _
  rw [reads e]

theorem expands87 : expands source87 := by
  intro U w f n h
  have a : Solves (source87 U f) (.seq (raise .inc) fetch) n (f n) := by
    have r : Solves (source87 U f) (.seq (raise .inc) fetch) n (directory U f (n*2)) :=
      .seq (timesTwo _ _) (fetches _ _ _)
    rwa [show directory U f (n*2) = f n from base _ _ _] at r
  exact w _ h (Nat.le_trans (by decide : depth (.seq (raise .inc) fetch) ≤ 256) h) a

def engine87 := boost source87 mobilize engine86
def gauge87 := liftGauge fuel gauge86
def control87 := engine87 control86
def meter87 := gauge87 meter86
theorem imp87 : Improves engine87 gauge87 :=
  (boostOK mobile expands87).gives imp86

theorem sound87 : Sound control87 meter87 := imp87.preserves sound86
theorem faster87 : Outruns control87 control86 := imp87.outruns sound86
theorem taller87 : Taller meter87 meter86 := imp87.taller sound86

theorem stronger87 {U} (u : Lift U) {f : Rate}
    (hf : ∀ n, 256 ≤ n → 0 < f n) :
    Escapes (control87 U f) (source87 U f) := by
  intro n h p v l s
  exact (train mobile imp86 sound86).overSource source87 u f h (hf n h) l s
end Levels

namespace Drops
def run := Levels.control87 price Infill.run
end Drops

namespace Summit
open Levels

def rank87 : Rate := fun x => meter87 one x (rank86 x)

theorem floor87 : Track rank87 Drops.run :=
  track (sound87.valid (basic Drops.strict)) floor86

theorem higher87 : Higher rank86 rank87 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Drops.strict).grows h (rank86 x))
    (sound87.cover (basic Drops.strict).grows h _)

theorem beyond87 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank86) x < rank87 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Drops.strict).grows h (rank86 x))
    (sound87.cover (basic Drops.strict).grows h _)

theorem escape87 : Desk.Escapes Drops.run Infill.run := sound87.acts Drops.strict _
end Summit

theorem Drops.resists : Desk.Escapes Drops.run (Levels.source87 Drops.price Infill.run) :=
  Levels.stronger87 Drops.strict fun n h =>
    Nat.zero_lt_of_lt (Summit.above h (Summit.floor86 n h) (Nat.le_refl n))

def eightySeventhEntry := Drops.run eightySixthEntry

theorem Altitude.stage87 : Altitude.Clears 10 Drops.run :=
  Altitude.advance Altitude.stage86 (Summit.escape87)

namespace PlotScale
theorem eightySeventhJump :
    repeatOp unit (Summit.count Summit.rank87 eightySixthEntry) eightySixthEntry < eightySeventhEntry :=
  Summit.floor87 _ eightySixthLarge _ (Nat.le_refl _)
end PlotScale

theorem eightySeventhWins : eightySixthEntry < eightySeventhEntry :=
  Altitude.wins Altitude.stage87 eightySixthLarge

theorem eightySeventhWider : Altitude.Wider eightyFifthEntry eightySixthEntry eightySeventhEntry :=
  Altitude.wider Altitude.stage87 eightyFifthLarge eightySixthWins

theorem eightySeventhLarge : 256 ≤ eightySeventhEntry :=
  Nat.le_trans eightySixthLarge (Nat.le_of_lt eightySeventhWins)

end
end TreeColors
