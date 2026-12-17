import ColorBank

namespace TreeColors
noncomputable section
namespace Modes
open Machine

theorem barrier {n} (a : 256 ≤ n) :
    3 * 2^(repeatOp PlotScale.unit (best n) (best n)) ≤ width n := by
  obtain ⟨p,e,l,u⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g : n < best n := exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have r := Threshold.reads (by omega : 4 ≤ best n) u
  apply (parityCost _ _).mp
  exact (optimum n).1 _ ⟨Threshold.device p e,⟨l,Nat.le_trans Threshold.fits a⟩,r⟩

theorem lower {n} (a : 256 ≤ n) : repeatOp PlotScale.unit (best n) n < width n := by
  have g : n < best n := exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have h := PlotScale.iterMono (by omega : 4 ≤ n) (Nat.le_of_lt g) (best n)
  have v := @Nat.lt_two_pow_self (repeatOp PlotScale.unit (best n) (best n))
  have u := barrier a
  omega

end Modes

theorem thirtyNinthLarge : 256 ≤ thirtyNinthEntry :=
  Nat.le_trans thirtyEighthLarge (Nat.le_of_lt thirtyNinthWins)

namespace PlotScale
theorem fortiethJump : repeatOp unit (Machine.best thirtyNinthEntry) thirtyNinthEntry < fortiethEntry :=
  Modes.lower thirtyNinthLarge
end PlotScale

theorem fortiethWins : thirtyNinthEntry < fortiethEntry := by
  have h := thirtyNinthLarge
  have u : 4 ≤ thirtyNinthEntry := Nat.le_trans (by decide) h
  have b : thirtyNinthEntry < Machine.best thirtyNinthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < thirtyNinthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps u (by omega : 0 < Machine.best thirtyNinthEntry))
    PlotScale.fortiethJump

end
end TreeColors
