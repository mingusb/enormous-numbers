import ColorCapacity

namespace TreeColors
noncomputable section
namespace Receipts
open Vectors

theorem ample {n} (h : 4 ≤ n) : 4*PlotScale.unit n ≤ finish n n := by
  let r := n-3
  let t := repeatOp (finish (0+r+2)) n n
  have p : arrows n (r+1) n ≤ t :=
    compareRepeats (grows (0+r)) (scale h r 0) (by omega : 1 ≤ n) (Nat.le_refl n) n
  have q : n ≤ t := longer (grows (0+r)) _ (Nat.zero_le _)
  have e : 4 ≤ t := Nat.le_trans h q
  have u : 4*t ≤ finish (0+r+3) n := by
    rw [finish]
    exact Nat.le_trans (Nat.mul_le_mul_right t e) (Nat.le_trans (squareBound t e) (grows (0+r) t))
  rw [show 0+r+3=n by unfold r; omega] at u
  rw [show r+1=n-2 by unfold r; omega] at p
  exact Nat.le_trans (Nat.mul_le_mul_left 4 p) u

theorem immense {n} (h : 4 ≤ n) : PlotScale.unit n < Reactor.total n / 2 := by
  obtain ⟨m,t⟩ := Reactor.full n (Nat.le_refl n) n Reactor.noneLeft
  have g : m < Reactor.total n := Census.more (Reactor.finite n) (Reactor.stops n _ _ _) t
  have v := Reactor.output t
  simp only [Reactor.stores,Nat.add_zero] at v
  have b := ample h
  have e := PlotScale.rise h
  omega

theorem bits {n} (h : 4 ≤ n) : 2^PlotScale.unit n < cost (Reactor.total n) :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2) (immense h)) (manyNeeded _)

end Receipts

theorem fortyFifthBits : 2^PlotScale.unit fortyFourthEntry < fortyFifthEntry :=
  Receipts.bits (Nat.le_trans (by decide) fortyFourthLarge)

end
end TreeColors
