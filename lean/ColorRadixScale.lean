import ColorReserve

namespace TreeColors
noncomputable section
namespace Radix
open PlotScale

theorem before {n x k : Nat} (h : 2 ≤ n) (a : 0 < seq n x k) :
    k < duration n x := by
  apply Nat.lt_of_not_ge
  intro t
  have z : seq n x k = 0 := by
    clear a
    induction t with
    | refl => exact ended h _
    | @step k _ ih =>
      rw [seq,ih,changeZero (by omega : 2 ≤ n+k)]
  omega

theorem whole {n} (h : 4 ≤ n) : n ≤ window n := by
  have g (i) : n ≤ repeatOp towerStep i n := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [repeatOp]
      exact Nat.le_trans ih (Nat.le_of_lt (steps (by omega) (by omega : 0 < repeatOp towerStep i n)))
  exact g n

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (window n) n < run n := by
  let x := n^(n^n)
  let V := fun b => seq n x (b-n)
  have w : Track n V := by
    intro b r
    unfold V
    rw [show b+1-n=b-n+1 by omega,seq,Nat.add_sub_of_le r]
  have a : 1 + n^n + (n+1)*(n*n^n) ≤ V n := by
    unfold V
    rw [Nat.sub_self]
    exact enough h
  obtain ⟨t,u,g,m⟩ := several (paysGroup w h) bigSave
    (fun i z => Nat.le_of_lt (steps z (by omega : 0 < i)))
    (add (const 1) (pow baseSave)) (n+1) n (Nat.le_refl n) n h (Nat.le_refl _) a
  change 1+t^t ≤ V t at m
  change repeatOp unit (window n) (window n) ≤ t at g
  have r := Nat.le_trans (iterMono h (whole h) (window n)) g
  obtain ⟨c,_,s,v⟩ := oneBig w (const 1) h u m
  have y : t < unit t := rise (by omega)
  have a := before (by omega : 2 ≤ n) (show 0 < seq n x (c-n) from v)
  change _ < duration n x
  omega

end Radix

theorem fourteenthLarge : 64 ≤ fourteenthEntry :=
  Nat.le_trans thirteenthLarge (Nat.le_of_lt fourteenthWins)

namespace PlotScale

theorem fifteenthJump : repeatOp unit (Radix.window fourteenthEntry) fourteenthEntry < fifteenthEntry :=
  Radix.lower (Nat.le_trans (by decide : 4 ≤ 64) fourteenthLarge)

end PlotScale

theorem fifteenthWins : fourteenthEntry < fifteenthEntry := by
  have h : 4 ≤ fourteenthEntry := Nat.le_trans (by decide : 4 ≤ 64) fourteenthLarge
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) h) (Radix.whole h))) PlotScale.fifteenthJump

end
end TreeColors
