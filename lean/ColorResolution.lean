import ColorInfill

namespace TreeColors
noncomputable section
namespace Desk
open Cmd

def recycle := seq (seq dup ask) (seq (loop (body ask)) del)

theorem repeated (f : Rate) (n) : Solves f recycle n (repeatOp f (f n) n) :=
  .seq (.seq .dup .ask)
    (.seq (cycling (p:=ask) (g:=f) (fun _ => .ask) _ _) .del)

def Huge (f : Rate) (n z : Nat) :=
  2^(repeatOp f (f n) n) < z-n ∧ 2^(repeatOp f (f n) n) < z/n

theorem Gain.huge {f n z} (a : Gain f n n z) (h : 256 ≤ n) : Huge f n z :=
  a (Nat.le_trans (by decide : depth recycle + 5 ≤ 256) h) (repeated _ _)

theorem Gain.direct {f n z} (a : Gain f n n z) (h : 256 ≤ n) :
    2^n < z-n ∧ 2^n < z/n :=
  a (p:=seq dup del) (by change 2+5 ≤ n;omega) (.seq .dup .del)

end Desk

namespace Infill
def run := Levels.control86 price Slots.run
end Infill

namespace Summit
open Levels

def rank86 : Rate := fun x => meter86 one x (rank85 x)

theorem floor86 : Track rank86 Infill.run :=
  track (sound86.valid (basic Infill.strict)) floor85

theorem higher86 : Higher rank85 rank86 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Infill.strict).grows h (rank85 x))
    (sound86.cover (basic Infill.strict).grows h _)

theorem beyond86 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank85) x < rank86 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Infill.strict).grows h (rank85 x))
    (sound86.cover (basic Infill.strict).grows h _)

theorem escape86 : Desk.Escapes Infill.run Slots.run := sound86.acts Infill.strict _
end Summit

theorem Infill.connected : Desk.Escapes Infill.run (Levels.directory Infill.price Slots.run) :=
  Levels.switches86 Infill.strict _

def eightySixthEntry := Infill.run eightyFifthEntry

theorem Altitude.stage86 : Altitude.Clears 9 Infill.run :=
  Altitude.advance Altitude.stage85 (Summit.escape86)

namespace PlotScale
theorem eightySixthJump :
    repeatOp unit (Summit.count Summit.rank86 eightyFifthEntry) eightyFifthEntry < eightySixthEntry :=
  Summit.floor86 _ eightyFifthLarge _ (Nat.le_refl _)
end PlotScale

theorem eightySixthWins : eightyFifthEntry < eightySixthEntry :=
  Altitude.wins Altitude.stage86 eightyFifthLarge

theorem eightySixthWider : Altitude.Wider eightyFourthEntry eightyFifthEntry eightySixthEntry :=
  Altitude.wider Altitude.stage86 eightyFourthLarge eightyFifthWins

theorem eightySixthLarge : 256 ≤ eightySixthEntry :=
  Nat.le_trans eightyFifthLarge (Nat.le_of_lt eightySixthWins)

end
end TreeColors
