import ColorParcels

namespace TreeColors
noncomputable section
namespace Levels
open Desk Summit

theorem firstGain : Gaining one := fun _ _ d => Nat.lt_succ_self d

theorem passValue {T P} (s : Sound T P) (a : Rate) {x} (h : 256 ≤ x) :
    ArrowRows.step (count a) x < P one x (a x) :=
  Nat.lt_of_lt_of_le (beyondValue firstGain h (a x)) (s.cover firstGain h (a x))

theorem passLevel {T P} (s : Sound T P) (a : Rate) :
    Higher a (fun x => P one x (a x)) :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain firstGain h (a x)) (s.cover firstGain h (a x))

def growth91 := boost source91 growth90
def rate91 := liftGauge rate90
def engine91 := growth91 engine90
def gauge91 := rate91 gauge90
def control91 := engine91 control90
def meter91 := gauge91 meter90

theorem build91 : Builds growth91 rate91 := boostOK build90 expands91
theorem imp91 : Improves engine91 gauge91 := build91.gives imp90

theorem sound91 : Sound control91 meter91 := imp91.preserves sound90
theorem faster91 : Outruns control91 control90 := imp91.outruns sound90
theorem taller91 : Taller meter91 meter90 := imp91.taller sound90

theorem stronger91 {U} (u : Lift U) {f : Rate}
    (hf : ∀ n, 256 ≤ n → 0 < f n) :
    Escapes (control91 U f) (source91 U f) := by
  intro n h p v l s
  exact (train build90 imp90 sound90).overSource source91 u f h (hf n h) l s

end Levels

namespace Parcels
def run := Levels.control91 price Scales.run
end Parcels

namespace Summit
open Levels

def rank91 : Rate := fun x => meter91 one x (rank90 x)

theorem floor91 : Track rank91 Parcels.run :=
  track (sound91.valid (basic Parcels.strict)) floor90

theorem higher91 : Higher rank90 rank91 :=
  passLevel sound91 rank90

theorem beyond91 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank90) x < rank91 x :=
  passValue sound91 rank90 h

theorem escape91 : Desk.Escapes Parcels.run Scales.run := sound91.acts Parcels.strict _
end Summit

namespace Parcels
open Levels Desk

theorem resists : Escapes run (source91 price Scales.run) :=
  stronger91 strict fun n h =>
    Nat.zero_lt_of_lt (Summit.above h (Summit.floor90 n h) (Nat.le_refl n))

theorem againstEveryKind (k i : Nat) (p : Cmd) :
    ∃ b, ∀ n, b ≤ n → ∀ v,
      Solves (TypesUp.lower k (fun H => repeatOp (TypesUp.seed k) i H)
        (source90 price Scales.run)) p n v →
        2^v < run n - n ∧ 2^v < run n / n :=
  Relative.eventuallyExceeds resists (noCeiling91 _ _ k i).1 p

end Parcels

def ninetyFirstEntry := Parcels.run ninetiethEntry

theorem Altitude.stage91 : Altitude.Clears 14 Parcels.run :=
  Altitude.advance Altitude.stage90 (Summit.escape91)

namespace PlotScale
theorem ninetyFirstJump :
    repeatOp unit (Summit.count Summit.rank91 ninetiethEntry) ninetiethEntry < ninetyFirstEntry :=
  Summit.floor91 _ ninetiethLarge _ (Nat.le_refl _)
end PlotScale

theorem ninetyFirstWins : ninetiethEntry < ninetyFirstEntry :=
  Altitude.wins Altitude.stage91 ninetiethLarge

theorem ninetyFirstWider : Altitude.Wider eightyNinthEntry ninetiethEntry ninetyFirstEntry :=
  Altitude.wider Altitude.stage91 eightyNinthLarge ninetiethWins

theorem ninetyFirstLarge : 256 ≤ ninetyFirstEntry :=
  Nat.le_trans ninetiethLarge (Nat.le_of_lt ninetyFirstWins)

end
end TreeColors
