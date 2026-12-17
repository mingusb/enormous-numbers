import ColorUnary

namespace TreeColors
noncomputable section
namespace Intervals
open PlotScale

theorem onePow (x : Nat) : arrows 2 1 x = 2^x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change 2 * arrows 2 1 x = _
    rw [ih,Nat.pow_succ,Nat.mul_comm]

theorem doubleNext {x y : Nat} (a : 4 ≤ x) (b : x < y) : 2^unit x ≤ unit y := by
  have u : 2 ≤ x := by omega
  have c : 2 ≤ x+1 := by omega
  apply Nat.le_trans _ (monotone (x:=x+1) (by omega) b)
  rw [← onePow]
  have h : unit x ≤ arrows (x+1) (x-2+1) x :=
    Nat.le_trans (bases u (Nat.le_succ x) _ x x (Nat.le_refl x)) (level c _)
  have p := bases c (Nat.le_refl _) (x-2) _ _ h
  have q := Nat.le_trans (bases (by decide : 2 ≤ 2) c 1 (unit x) _ (Nat.le_refl _))
    (levels c (by omega : 1 ≤ x-2) _)
  apply Nat.le_trans q
  unfold unit
  rw [show x+1-2 = x-2+1 by omega]
  exact p

theorem exponential {x y} (a : 4 ≤ x) (b : x < y) (k) :
    2^(repeatOp unit (k+1) x) ≤ repeatOp unit (k+1) y := by
  induction k with
  | zero => exact doubleNext a b
  | succ k ih =>
    exact doubleNext (iterBound a _) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self ih)

def marked (j) := strip j ++ [true]

theorem landmark (i j) : pad (marked j) i = true ↔ i = j := by
  simp only [pad,marked,strip,List.getD_eq_getElem?_getD]
  by_cases g : i < j
  · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate,ite_eq_left g]
    simp;omega
  rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
  cases t : i-j with
  | zero => simp;omega
  | succ k => simp;omega

theorem seen (m i j) :
    Scan.seen (pad (marked j)) i m = true ↔ i ≤ j ∧ j < i+m := by
  induction m generalizing i with
  | zero => simp [Scan.seen]
  | succ m ih =>
    rw [Scan.seen,Bool.or_eq_true,landmark,ih];omega

theorem obstruction {n s} (h : Suite.Allowed n (fun x => Scan.seen x 0 (s+1))) :
    s+1 < 2^(depth n) := by
  apply Nat.lt_of_not_ge
  intro e
  have a := unary (depth n) s (s+1) (.inr ⟨e,by omega⟩)
  have g := (optimum n).1 _ h _ _ (snoc true _ _ _ a)
  have u := (seen (s+1) 0 s).mpr (by omega)
  have v := (seen (s+1) 0 (s+1)).mp (g ▸ u)
  omega

theorem lower {n : Nat} (h : 64 ≤ n) :
    repeatOp unit (Machine.best n) n < depth n := by
  obtain ⟨p,e,l,b⟩ := (Machine.bestSpec (by omega : 2 ≤ n)).1
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have t := obstruction (n:=n) (s:=repeatOp unit (Machine.best n) (Machine.best n)+1)
    ⟨Scan.device p e,⟨l,Nat.le_trans Scan.overhead h⟩,Scan.window (by omega) b⟩
  have z : 2^(repeatOp unit (Machine.best n) n) ≤
      repeatOp unit (Machine.best n) (Machine.best n) := by
    have a := exponential (by omega : 4 ≤ n) g (Machine.best n-1)
    rwa [show Machine.best n-1+1 = Machine.best n by omega] at a
  apply Nat.lt_of_not_ge
  intro w
  have := Nat.pow_le_pow_right (by decide : 0 < 2) w
  omega

end Intervals

theorem fortyThirdLarge : 256 ≤ fortyThirdEntry :=
  Nat.le_trans fortySecondLarge (Nat.le_of_lt fortyThirdWins)

namespace PlotScale
theorem fortyFourthJump : repeatOp unit (Machine.best fortyThirdEntry) fortyThirdEntry < fortyFourthEntry :=
  Intervals.lower (Nat.le_trans (by decide : 64 ≤ 256) fortyThirdLarge)
end PlotScale

theorem fortyFourthWins : fortyThirdEntry < fortyFourthEntry := by
  have h := fortyThirdLarge
  have b : fortyThirdEntry < Machine.best fortyThirdEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fortyThirdEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fortyThirdEntry))
    PlotScale.fortyFourthJump

end
end TreeColors
