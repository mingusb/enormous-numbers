import ColorInterval

namespace TreeColors
noncomputable section
namespace Dyadic

theorem firstCrossing {n q} (h : 5 ≤ n) (g : Good n q) :
    ∃ i, den i ≤ q ∧ n-3 ≤ phase i := by
  obtain ⟨a,p,j,t⟩ := g
  obtain ⟨i,b,u⟩ := naturalsLeast (fun k => q < den k)
    ⟨q,by have := (growth q).1; omega⟩
  have c : q^n < 2 * den i := Nat.lt_of_not_ge (fun r =>
    incompatible (separates a b r) t)
  cases i with
  | zero =>
    have s := Nat.le_trans (Nat.pow_le_pow_left a 5)
      (Nat.pow_le_pow_right (by omega : 0 < q) h)
    change _ < 2*16 at c
    omega
  | succ i =>
    have l : den i ≤ q := Nat.le_of_not_lt (fun k => Nat.not_succ_le_self i (u i k))
    refine ⟨i,l,?_⟩
    apply Nat.le_of_not_gt
    intro z
    apply Nat.not_le_of_gt c
    rw [den,Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left l _) a)
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem delay {n q} (h : 5 ≤ n) (g : Good n q) :
    Cells.ack (2*n) n + 16 ≤ q := by
  obtain ⟨i,e,v⟩ := firstCrossing h g
  have s := Nat.le_trans (Ramsey.weak starts v) (current i).1
  rw [show n-3 = (n-4)+1 by omega,start, show n-4+4 = n by omega] at s
  have := (growth i).1
  omega

theorem lower {n} (h : 5 ≤ n) : PlotScale.unit n < least n := by
  have v := delay h (attained n).1
  have w := Cells.fast n n
  have t := Reactor.payoff (by omega : 4 ≤ n)
  omega

end Dyadic

theorem thirtySeventhLarge : 256 ≤ thirtySeventhEntry :=
  Nat.le_trans thirtySixthLarge (Nat.le_of_lt thirtySeventhWins)

namespace PlotScale
theorem thirtyEighthJump : unit thirtySeventhEntry < thirtyEighthEntry :=
  Dyadic.lower (Nat.le_trans (by decide : 5 ≤ 256) thirtySeventhLarge)
end PlotScale

theorem thirtyEighthWins : thirtySeventhEntry < thirtyEighthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtySeventhLarge)) PlotScale.thirtyEighthJump

end
end TreeColors
