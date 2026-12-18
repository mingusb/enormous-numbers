import CanopyAddresses

/-! A concrete, first comparison that uses variable Knuth
arrows. A second comparison will let the operation itself vary. -/

namespace Canopy.Witness
open TreeColors
noncomputable section

variable {b : Scale} {n m x : Nat}

theorem K_repeat (h : 2 ≤ x) (i) : 2 ≤ repeatOp K i x := by
  induction i with
  | zero => exact h
  | succ i a => exact Nat.le_trans a (Nat.le_of_lt (K_inflates a))

theorem K_stage (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (d : x ≤ b n) (i) :
    repeatOp K i x ≤ run b (stage b i) n := by
  induction i with
  | zero => exact d
  | succ i ih =>
    have e := Nat.lt_trans (reflectedK w (stage b i) l) (through w (stage b i) n)
    exact Nat.le_trans (K_mono (K_repeat h i) ih) (Nat.le_of_lt e)

theorem K_bound (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (a : x ≤ n) :
    2 ^ repeatOp K x x < finish b n := by
  have d := Nat.lt_of_le_of_lt a (w.tall n)
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (K_stage w l h (Nat.le_of_lt d) x))
    (complete w d)

end
end Canopy.Witness

namespace TreeColors
open Canopy Canopy.Witness ArrowRows
noncomputable section
attribute [local irreducible] hundredThirdEntry hundredFourthEntry reserve

theorem hundredFourthKnuth :
    2 ^ repeatOp K hundredThirdEntry hundredThirdEntry < hundredFourthEntry := by
  delta hundredFourthEntry Canopy.value
  have t := Summit.provision104 ⟨hundredThirdLarge,Nat.le_refl _⟩
  have s := Summit.rowDoubles Summit.rank104 hundredThirdLarge
  have a := Nat.lt_trans s (Nat.lt_trans Nat.lt_two_pow_self t)
  have d := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_of_lt a)
  exact K_bound growing fundedK (Nat.le_trans (by decide : 2 ≤ 256) hundredThirdLarge) d

theorem hundredFourthAll {q f} (s : height (advance q) ≤ 2^512)
    (h : computes (run reserve (core reserve)) q f) :
    Canopy.tower (f (reserve 0)+3) (reserve (reserve 0)) < hundredFourthEntry := by
  delta hundredFourthEntry Canopy.value Canopy.finish
  exact uniformly growing h (Witness.range s)

end
end TreeColors
