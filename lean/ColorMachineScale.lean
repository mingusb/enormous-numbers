import ColorMachine
import ColorPlot

/-! A fixed procedure using only variable access, zero, unit changes,
tests, multiplication, and recursion. It has two modes. -/
namespace TreeColors
noncomputable section
namespace Machine
open Expr

/-- The second argument selects iteration (zero) or the arrow
recursion (rank plus one). -/
def routine := test y
  (test z x (call (call x (dec x) x) zero (dec z)))
  (test (dec y) (mul x z)
    (test z (inc zero) (call x (dec y) (call x y (dec z)))))

def main := call x zero (call x (dec x) x)

theorem exactSize : cost routine + cost main = 41 := by decide +kernel

theorem small : cost routine + cost main < 64 :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq exactSize) (by decide)

theorem rankRun (k b a : Nat) : Eval routine routine a (k+1) b (arrows a k b) := by
  induction k generalizing b with
  | zero => exact .no .vy (.yes (.down .vy) (.product .vx .vz))
  | succ k ih =>
    induction b with
    | zero => exact .no .vy (.no (.down .vy) (.yes .vz (.up .lit)))
    | succ b hb =>
      exact .no .vy (.no (.down .vy) (.no .vz
        (.run .vx (.down .vy) (.run .vx .vy (.down .vz) hb) (ih _))))

theorem unitRun {a : Nat} (l : 4 ≤ a) (b c : Nat) :
    Eval routine (call x (dec x) x) a b c (PlotScale.unit a) := by
  apply Eval.run .vx (.down .vx) .vx
  rw [show a-1 = a-2+1 by omega]
  exact rankRun _ _ _

theorem outerRun {a : Nat} (h : 4 ≤ a) (k : Nat) :
    Eval routine routine a 0 k (repeatOp PlotScale.unit k a) := by
  induction k generalizing a with
  | zero => exact .yes .vy (.yes .vz .vx)
  | succ k ih =>
    rw [Vectors.turn]
    have t := PlotScale.rise h
    exact .yes .vy (.no .vz
      (.run (unitRun h ..) .lit (.down .vz) (ih (by omega))))

theorem demonstration {n} (h : 4 ≤ n) :
    Eval routine main n 0 0 (repeatOp PlotScale.unit (PlotScale.unit n) n) :=
  .run .vx .lit (unitRun h ..) (outerRun h _)

theorem lower {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (PlotScale.unit n) n < best n :=
  exceed (Nat.lt_of_lt_of_le small h) (demonstration (by omega))

end Machine

namespace PlotScale

theorem steps {n} (h : 4 ≤ n) {k : Nat} (p : 0 < k) : n < repeatOp unit k n := by
  have b (i : Nat) : n+i ≤ repeatOp unit i n := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (rise (iterBound h i))
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p) (b k)

theorem baseLarge : 64 ≤ seventhEntry :=
  Nat.le_trans (Nat.le_trans (by decide +kernel : 64 ≤ 2^512)
    (Nat.le_of_lt (rises maskGrowth _))) (Nat.le_of_lt (Nat.lt_trans secondWins
      (Nat.lt_trans thirdWins (Nat.lt_trans fourthWins (Nat.lt_trans fifthWins
        (Nat.lt_trans sixthWins seventhWins))))))

theorem eighthJump : repeatOp unit (unit seventhEntry) seventhEntry < eighthEntry :=
  Machine.lower baseLarge

end PlotScale

theorem seventhLarge : 4 ≤ seventhEntry :=
  Nat.le_trans sixthLarge (Nat.le_of_lt seventhWins)

theorem eighthWins : seventhEntry < eighthEntry :=
  Nat.lt_trans (PlotScale.steps seventhLarge (Nat.lt_trans
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) seventhLarge) (PlotScale.rise seventhLarge)))
    PlotScale.eighthJump

end
end TreeColors
