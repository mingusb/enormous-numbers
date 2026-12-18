import DovetailAssign
import DovetailResults

namespace TreeColors
open Dovetail Horizon
noncomputable section
attribute [local irreducible] hundredFifthEntry hundredSixthEntry
  Code.width Dovetail.finish Horizon.span distance places

theorem Horizon.baseCovered (n : Nat) : 105 * n ≤ Horizon.span n := by
  unfold Horizon.span
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem Horizon.forward {a b c e : Nat} (l : a < b) (u : b < c) (v : c ≤ e) :
    a + 1 < e :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt l) (Nat.lt_of_lt_of_le u v)

theorem hundredSixthRoom :
    4 ≤ Code.width ∧ 105 * hundredFifthEntry < Code.width ∧
      distance hundredFifthEntry + 1 < places Code.width := by
  have u : 4 ≤ Code.width := Nat.le_trans (by decide : 4 ≤ 256)
    (Nat.le_trans hundredFifthLarge (Nat.le_of_lt hundredSixthWidth))
  exact ⟨u,Nat.lt_of_le_of_lt (Horizon.baseCovered _) hundredSixthBudget,
    Horizon.forward hundredSixthDepth.2.2 hundredSixthBudget (placesCount u).1⟩

/-- Every protected job and every word of F symbols over F letters
gets its own distinct position among the leading decimal zeros. -/
theorem hundredSixthPlaces {xs : List Nat} (ord : List.Pairwise Nat.lt xs)
    (h : 104 < xs.length) (e : xs[104] = hundredFifthEntry) :
    0 < (xs.take 105).sum ∧
    (∀ i ≤ places Code.width,
      (xs.take 105).sum * 10^i < hundredSixthEntry ∧
      (xs.take 105).sum * 10^i / hundredSixthEntry = 0) ∧
    ∀ p s, Label Code.width (finish Code.width) p s →
      ((xs.take 105).sum * 10^(ticket (finish Code.width) p s + 1) /
        hundredSixthEntry) % 10 = 0 := by
  obtain ⟨d,b,_⟩ := hundredSixthRoom
  have l := (Horizon.firstGroup ord h).2
  rw [e] at l
  have a := Nat.le_trans l (Nat.le_of_lt b)
  unfold hundredSixthEntry
  exact ⟨(hundredSixthCombined ord h e).1,fun _ u => leadingPlaces d a u,
    fun _ _ z => ticketZero d a z⟩

end
end TreeColors
