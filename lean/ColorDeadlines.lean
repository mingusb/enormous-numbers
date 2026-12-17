import ColorSignals

namespace TreeColors
noncomputable section
namespace Signals
open Machine Scan Expr PlotScale

theorem stops (k : Nat) : final (fun s => s ≤ k) (k+1) := by
  refine ⟨k,rfl,fun a => Nat.not_succ_le_self k (Eq.mp a (Nat.le_refl k)),?_⟩
  intro j p d
  exact d (propext (by omega))

theorem pulse {p e r n} (s : Eval p e n 0 0 r) (O : Rate) (a : 4 ≤ O r) :
    lamp O n (Beacons.tall p (replace zero e) x) = (fun j => j ≤ Stair.layer 1 (O r)) := by
  funext j
  apply propext
  have h : Eval p (replace zero e) n j 0 r := (replaceRun .lit e r).mpr s
  have q : Eval Bid.proc (Beacons.probe x) (O r) j n (j-Stair.layer 1 (O r)) :=
    .run .lit (.up .vy) (.run .vx .lit .vx (Bid.outer a _)) (Bid.sub _ _)
  constructor
  · rintro ⟨t,u,g⟩
    obtain rfl := Machine.unique u h
    exact Nat.le_of_sub_eq_zero (Machine.unique q g)
  intro l
  rw [Nat.sub_eq_zero_of_le l] at q
  exact ⟨_,h,q⟩

theorem jump {n} (h : 256 ≤ n) (O : Rate) (a : 4 ≤ O (Machine.best n)) :
    Stair.layer 1 (O (Machine.best n)) < latest O n := by
  obtain ⟨p,e,l,s⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have z : outputs O n (Stair.layer 1 (O (Machine.best n))+1) := by
    refine ⟨Beacons.tall p (replace zero e) x,⟨?_,?_⟩,?_⟩
    · simpa only [Beacons.tall,freeze] using l
    · exact Nat.le_trans (by decide +kernel : cost Bid.proc + cost (Beacons.probe x) ≤ 256) h
    rw [pulse s O a]
    exact stops _
  exact (attained z).2 _ z

theorem enough {n} (h : 256 ≤ n) (j) : n ≤ repeatOp Machine.best j n := by
  induction j with
  | zero => exact Nat.le_refl n
  | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt (Beacons.base (Nat.le_trans h ih)))

theorem above {n} (h : 256 ≤ n) (j) : repeatOp Machine.best j n ≤ tier j n := by
  induction j generalizing n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have b := Beacons.base h
    have z : 256 ≤ Machine.best n := by omega
    have u := ih z
    have g := enough z j
    have v : 4 ≤ tier j (Machine.best n) := by omega
    rw [Vectors.turn]
    exact Nat.le_trans u (Nat.le_of_lt (Nat.lt_trans (Stair.grows _ _ v) (jump h (tier j) v)))

def depth (n) := repeatOp Machine.best (n+1) n

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (depth n) n < time n := by
  have b := Beacons.base h
  have z : 256 ≤ Machine.best n := by omega
  have u := above z n
  have g := enough z n
  have v : 4 ≤ tier n (Machine.best n) := by omega
  have e : depth n = repeatOp Machine.best n (Machine.best n) := Vectors.turn _ _ _
  have k := Stair.mono 1 _ _ (by omega : 4 ≤ depth n) (by rw [e]; exact u)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (iterMono (by omega : 4 ≤ n) (by omega) _) k)
    (jump h (tier n) v)
end Signals

theorem sixtyFourthLarge : 256 ≤ sixtyFourthEntry :=
  Nat.le_trans sixtyThirdLarge (Nat.le_of_lt sixtyFourthWins)

namespace PlotScale
theorem sixtyFifthJump :
    repeatOp unit (Signals.depth sixtyFourthEntry) sixtyFourthEntry < sixtyFifthEntry :=
  Signals.lower sixtyFourthLarge
end PlotScale

theorem sixtyFifthWins : sixtyFourthEntry < sixtyFifthEntry := by
  have h := sixtyFourthLarge
  have b : sixtyFourthEntry ≤ Signals.depth sixtyFourthEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtyFourthEntry))
    PlotScale.sixtyFifthJump

end
end TreeColors
