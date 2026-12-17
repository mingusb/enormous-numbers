import ColorAscent

namespace TreeColors
noncomputable section
namespace Altitude
open PlotScale ArrowRows

theorem square {d f} (h : Clears d f) {n} (b : 256 ≤ n) : n*n < f n := by
  have v := (regular d).1 n (by omega)
  have s : n*n ≤ unit n := levels (by omega : 2 ≤ n) (Nat.zero_le _) n
  have t : unit n ≤ step (scale d) n :=
    reps ⟨b,Nat.le_refl _⟩ (by omega : 1 ≤ scale d n)
  exact Nat.lt_of_le_of_lt (Nat.le_trans s t) (h b)

theorem wins {d f} (h : Clears d f) {n} (b : 256 ≤ n) : n < f n :=
  Nat.lt_trans ((regular d).1 n (by omega)) (high h b)

def Wider (a b c : Nat) := b-a < c-b ∧ b*b < a*c

theorem wider {d f} {m n : Nat} (h : Clears d f) (p : 256 ≤ m) (q : m < n) :
    Wider m n (f n) := by
  have a := square h (by omega : 256 ≤ n)
  have l : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega : 2 ≤ n)
  have t : 1*f n ≤ m*f n := Nat.mul_le_mul_right _ (by omega : 1 ≤ m)
  rw [Nat.one_mul] at t
  constructor <;> omega

theorem levelOne : Clears 1 Trials.run := advance start (Trials.strict _)
end Altitude

theorem seventySeventhLarge : 256 ≤ seventySeventhEntry :=
  Nat.le_trans seventySixthLarge (Nat.le_of_lt seventySeventhWins)

namespace PlotScale
theorem seventyEighthJump :
    repeatOp unit (Altitude.scale 1 seventySeventhEntry) seventySeventhEntry < seventyEighthEntry :=
  Altitude.levelOne seventySeventhLarge
end PlotScale

theorem seventyEighthWins : seventySeventhEntry < seventyEighthEntry :=
  Altitude.wins Altitude.levelOne seventySeventhLarge

theorem seventyEighthWider : Altitude.Wider seventySixthEntry seventySeventhEntry seventyEighthEntry :=
  Altitude.wider Altitude.levelOne seventySixthLarge seventySeventhWins

theorem seventyEighthLarge : 256 ≤ seventyEighthEntry :=
  Nat.le_trans seventySeventhLarge (Nat.le_of_lt seventyEighthWins)

end
end TreeColors
