import ColorBeyondRows

namespace TreeColors
noncomputable section
namespace Levels
open Desk Exchange Summit OwnCode

def source88 : Source := fun U f => OwnCode.all (source87 U f)

theorem cannot88 (U f k p) :
    ∃ i, ¬ Solves (stages (source87 U f) k) p i (source88 U f i) :=
  explicitFailure _ k p

theorem expands88 : expands source88 := by
  intro U w f n h
  let q := Cmd.seq (raise .inc) (.seq (raise .inc) fetch)
  let g := source88 U f
  have b (x) : g (x*2) = source87 U f x := readWeave (stages _) 0 x
  have s : Solves g q n (g (n*2*2*2)) :=
    .seq (timesTwo _ _) (.seq (timesTwo _ _) (.seq (timesTwo _ _) .ask))
  have l : directory U f (n*2) = f n := base _ _ _
  rw [b,older87,l] at s
  exact w _ h (Nat.le_trans (by decide : depth q ≤ 256) h) s

def growth87 := boost source87 mobilize
def rate87 := liftGauge fuel
theorem build87 : Builds growth87 rate87 := boostOK mobile expands87

def growth88 := boost source88 growth87
def rate88 := liftGauge rate87
def engine88 := growth88 engine87
def gauge88 := rate88 gauge87
def control88 := engine88 control87
def meter88 := gauge88 meter87

theorem build88 : Builds growth88 rate88 := boostOK build87 expands88
theorem imp88 : Improves engine88 gauge88 := build88.gives imp87

theorem sound88 : Sound control88 meter88 := imp88.preserves sound87
theorem faster88 : Outruns control88 control87 := imp88.outruns sound87
theorem taller88 : Taller meter88 meter87 := imp88.taller sound87

theorem stronger88 {U} (u : Lift U) {f : Rate}
    (hf : ∀ n, 256 ≤ n → 0 < f n) :
    Escapes (control88 U f) (source88 U f) := by
  intro n h p v l s
  exact (train build87 imp87 sound87).overSource source88 u f h (hf n h) l s
end Levels

namespace OwnCode
def run := Levels.control88 settle Drops.run
end OwnCode

namespace Summit
open Levels

def rank88 : Rate := fun x => meter88 one x (rank87 x)

theorem floor88 : Track rank88 OwnCode.run :=
  track (sound88.valid (basic OwnCode.strict)) floor87

theorem higher88 : Higher rank87 rank88 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic OwnCode.strict).grows h (rank87 x))
    (sound88.cover (basic OwnCode.strict).grows h _)

theorem beyond88 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank87) x < rank88 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic OwnCode.strict).grows h (rank87 x))
    (sound88.cover (basic OwnCode.strict).grows h _)

theorem escape88 : Desk.Escapes OwnCode.run Drops.run := sound88.acts OwnCode.strict _
end Summit

theorem OwnCode.resists :
    Desk.Escapes OwnCode.run (Levels.source88 OwnCode.settle Drops.run) :=
  Levels.stronger88 OwnCode.strict fun n h =>
    Nat.zero_lt_of_lt (Summit.above h (Summit.floor87 n h) (Nat.le_refl n))

def eightyEighthEntry := OwnCode.run eightySeventhEntry

theorem Altitude.stage88 : Altitude.Clears 11 OwnCode.run :=
  Altitude.advance Altitude.stage87 (Summit.escape88)

namespace PlotScale
theorem eightyEighthJump :
    repeatOp unit (Summit.count Summit.rank88 eightySeventhEntry) eightySeventhEntry < eightyEighthEntry :=
  Summit.floor88 _ eightySeventhLarge _ (Nat.le_refl _)
end PlotScale

theorem eightyEighthWins : eightySeventhEntry < eightyEighthEntry :=
  Altitude.wins Altitude.stage88 eightySeventhLarge

theorem eightyEighthWider : Altitude.Wider eightySixthEntry eightySeventhEntry eightyEighthEntry :=
  Altitude.wider Altitude.stage88 eightySixthLarge eightySeventhWins

theorem eightyEighthLarge : 256 ≤ eightyEighthEntry :=
  Nat.le_trans eightySeventhLarge (Nat.le_of_lt eightyEighthWins)

end
end TreeColors
