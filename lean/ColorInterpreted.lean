import ColorWeighing

namespace TreeColors
noncomputable section
namespace Levels
open Desk Summit

def source90 : Source := fun U f => Scripts.book Relative.full (source89 U f)

def doubleBy : Nat → Cmd
  | 0 => .seq .dup .del
  | i+1 => .seq (doubleBy i) (raise .inc)

def twice (x : Nat) := x*2
theorem doubled (x i f) :
    Solves f (doubleBy i) x (repeatOp twice i x) := by
  induction i with
  | zero => exact .seq .dup .del
  | succ i ih => exact .seq ih (timesTwo _ _)

def Port (V : Source) (k : Nat) :=
  ∀ U f x, V U f (repeatOp twice k x) = f x

theorem Port.sufficient {V k} (j : Port V k) (s : depth (.seq (doubleBy k) .ask) ≤ 256) :
    expands V := by
  intro U u f n h
  have e : Solves (V U f) (.seq (doubleBy k) .ask) n (V U f (repeatOp twice k n)) :=
    .seq (doubled _ _ _) .ask
  rw [j] at e
  exact u _ h (Nat.le_trans s h) e

theorem port90 : Port source90 7 := by
  intro U f x
  exact (Scripts.recovers Relative.full (source89 U f) (x*2*2*2*2*2)).trans
    (recovers89 U f x)

theorem expands90 : expands source90 := Port.sufficient port90 (by decide)

def growth90 := boost source90 growth89
def rate90 := liftGauge rate89
def engine90 := growth90 engine89
def gauge90 := rate90 gauge89
def control90 := engine90 control89
def meter90 := gauge90 meter89

theorem build90 : Builds growth90 rate90 := boostOK build89 expands90
theorem imp90 : Improves engine90 gauge90 := build90.gives imp89

theorem sound90 : Sound control90 meter90 := imp90.preserves sound89
theorem faster90 : Outruns control90 control89 := imp90.outruns sound89
theorem taller90 : Taller meter90 meter89 := imp90.taller sound89

theorem stronger90 {U} (u : Lift U) {f : Rate}
    (hf : ∀ n, 256 ≤ n → 0 < f n) :
    Escapes (control90 U f) (source90 U f) := by
  intro n h p v l s
  exact (train build89 imp89 sound89).overSource source90 u f h (hf n h) l s

end Levels

namespace Scales
def run := Levels.control90 price Deletion.run
end Scales

namespace Summit
open Levels

def rank90 : Rate := fun x => meter90 one x (rank89 x)

theorem floor90 : Track rank90 Scales.run :=
  track (sound90.valid (basic Scales.strict)) floor89

theorem higher90 : Higher rank89 rank90 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Scales.strict).grows h (rank89 x))
    (sound90.cover (basic Scales.strict).grows h _)

theorem beyond90 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank89) x < rank90 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Scales.strict).grows h (rank89 x))
    (sound90.cover (basic Scales.strict).grows h _)

theorem escape90 : Desk.Escapes Scales.run Deletion.run := sound90.acts Scales.strict _
end Summit

namespace Scales
open Levels Desk

theorem resists : Escapes run (source90 price Deletion.run) :=
  stronger90 strict fun n h =>
    Nat.zero_lt_of_lt (Summit.above h (Summit.floor89 n h) (Nat.le_refl n))

theorem everyScript (q p : Cmd) :
    ∃ b, ∀ n, b ≤ n → ∀ v,
      Solves (Scripts.meaning Relative.full q (source89 price Deletion.run)) p n v →
        2^v < run n - n ∧ 2^v < run n / n :=
  Relative.eventuallyExceeds resists (Scripts.out _ _ _).1 p

theorem allLoops (q : Cmd) (k : Nat) (p : Cmd) :
    ∃ b, ∀ n, b ≤ n → ∀ v,
      Solves (repeatOp (Scripts.meaning Relative.full q) k (source89 price Deletion.run))
        p n v → 2^v < run n - n ∧ 2^v < run n / n :=
  Relative.eventuallyExceeds resists (Scripts.beyondLoop _ _ _ _).1 p

end Scales

def ninetiethEntry := Scales.run eightyNinthEntry

theorem Altitude.stage90 : Altitude.Clears 13 Scales.run :=
  Altitude.advance Altitude.stage89 (Summit.escape90)

namespace PlotScale
theorem ninetiethJump :
    repeatOp unit (Summit.count Summit.rank90 eightyNinthEntry) eightyNinthEntry < ninetiethEntry :=
  Summit.floor90 _ eightyNinthLarge _ (Nat.le_refl _)
end PlotScale

theorem ninetiethWins : eightyNinthEntry < ninetiethEntry :=
  Altitude.wins Altitude.stage90 eightyNinthLarge

theorem ninetiethWider : Altitude.Wider eightyEighthEntry eightyNinthEntry ninetiethEntry :=
  Altitude.wider Altitude.stage90 eightyEighthLarge eightyNinthWins

theorem ninetiethLarge : 256 ≤ ninetiethEntry :=
  Nat.le_trans eightyNinthLarge (Nat.le_of_lt ninetiethWins)

end
end TreeColors
