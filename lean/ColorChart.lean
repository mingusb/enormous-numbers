import ColorBorel

namespace TreeColors
noncomputable section
namespace PlotScale

theorem exceedsF {x} (h : 256 ≤ x) : Stair.layer 1 x < Machine.best x := by
  have p := rise (by omega : 4 ≤ x)
  exact Nat.lt_of_le_of_lt (Calculus.repeatBound (Stair.mono 0)
    (fun _ a => Nat.le_of_lt (Stair.grows 0 _ a)) (by omega : 4 ≤ x)
    (Nat.le_refl x) (Nat.le_of_lt p)) (Machine.lower (by omega))

theorem orderedRows {x} (h : 256 ≤ x) :
    1 < x ∧ x < unit x ∧ unit x < Machine.best x ∧
      Machine.best x < Beacons.chain x ∧ Beacons.chain x < Signals.depth x := by
  have p := Beacons.base h
  have l : 4 ≤ Machine.best x := by omega
  have t := Stair.iterUp (Stair.grows 1) l (x-1)
  have b (i) : repeatOp (Stair.layer 1) i (Machine.best x) ≤
      repeatOp Machine.best i (Machine.best x) := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have c := Stair.iterUp (Stair.grows 1) l i
      have d := Signals.enough (by omega : 256 ≤ Machine.best x) i
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt
        (Stair.mono 1 _ _ (by omega) ih) (exceedsF (by omega)))
  have u : unit x < Machine.best x :=
    Nat.lt_of_le_of_lt (Stair.higher (by omega : 4 ≤ x) (by decide : 0 ≤ 1)) (exceedsF h)
  refine ⟨by omega,rise (by omega),u,?_,?_⟩
  · unfold Beacons.chain Beacons.floor
    omega
  rw [Signals.depth,Vectors.turn]
  apply Nat.lt_of_le_of_lt (b (x-1))
  conv => rhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ x)]
  exact Beacons.base (Nat.le_trans (by omega : 256 ≤ Machine.best x)
    (Signals.enough (by omega) _))

theorem group {x} (h : 4 ≤ x) :
    x ≤ stack x x ∧ unit x ≤ Radix.window x ∧ unit x ≤ Stair.height x ∧
    unit x ≤ Front.gain x ∧ unit x ≤ Front.speed (Front.gain x) ∧ unit x ≤ Plans.haul x := by
  have q : unit x ≤ Front.gain x := by
    rw [Front.gainFormula]
    have c : 0 < x*x := Nat.mul_pos (by omega) (by omega)
    obtain ⟨r,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt c)
    rw [e,Vectors.turn]
    have a : unit x ≤ Front.speed x := Stair.higher h (Nat.zero_le _)
    have g := rise h
    exact Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _)
      (Stair.iterUp (f:=Front.speed) (fun i u => Stair.grows i i u) (by omega) r))
  have z := rise h
  exact ⟨stackBase (by omega) _,Stair.higher h (by decide : 0 ≤ 2),
    Stair.higher h (Nat.zero_le _),q,
    Nat.le_trans q (Nat.le_of_lt (Stair.grows _ _ (by omega : 4 ≤ Front.gain x))),
    Stair.higher h (Nat.zero_le _)⟩
end PlotScale

end
end TreeColors
