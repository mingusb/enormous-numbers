import ColorPisano

namespace TreeColors
noncomputable section
namespace Dial
open PlotScale Scan Query Suite

theorem formula {n k} (h : horizon n = k+1) : reset n (wait n) ∧ wait n = period k := by
  have same (t) : reset n t ↔ 0 < t ∧ returns (2^(k+1)) t := by
    rw [reset,silence,silence,h,divides]
  have v : reset n (period k) := (same _).mpr
    ⟨Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),arrives _⟩
  obtain ⟨e,g⟩ := minimumSpec (P:=reset n) ⟨_,v⟩
  have u := (same _).mp e
  exact ⟨e,Nat.le_antisymm (g _ v) (first _ _ u.1 u.2)⟩

theorem span {n} (h : 64 ≤ n) :
    repeatOp unit (Machine.best n) (Machine.best n) + 2 ≤ horizon n := by
  obtain ⟨p,e,l,b⟩ := (Machine.bestSpec (by omega : 2 ≤ n)).1
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have f : Allowed n (fun x => seen x 0 (repeatOp unit (Machine.best n) (Machine.best n)+2)) :=
    ⟨device p e,⟨l,Nat.le_trans overhead h⟩,window (by omega) b⟩
  exact (optimalOR _).2 _ ⟨_,tableOK (universal n _ f),tableHeight _ _⟩

theorem great {n} (h : 64 ≤ n) : 2^(2^repeatOp unit (Machine.best n) n) < wait n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have q := span h
  have v := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at v
  cases e : horizon n with
  | zero => omega
  | succ k =>
    rw [(formula e).2,period]
    have u := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2^repeatOp unit (Machine.best n) n ≤ k by omega)
    have p : 0 < 2^k := Nat.pow_pos (by decide)
    omega

theorem lower {n} (h : 64 ≤ n) : repeatOp unit (Machine.best n) n < wait n :=
  Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans Nat.lt_two_pow_self (great h))

end Dial

theorem fortySixthLarge : 256 ≤ fortySixthEntry :=
  Nat.le_trans fortyFifthLarge (Nat.le_of_lt fortySixthWins)

namespace PlotScale
theorem fortySeventhJump :
    repeatOp unit (Machine.best fortySixthEntry) fortySixthEntry < fortySeventhEntry :=
  Dial.lower (Nat.le_trans (by decide) fortySixthLarge)
end PlotScale

theorem fortySeventhWins : fortySixthEntry < fortySeventhEntry := by
  have h := fortySixthLarge
  have b : fortySixthEntry < Machine.best fortySixthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fortySixthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fortySixthEntry))
    PlotScale.fortySeventhJump

end
end TreeColors
