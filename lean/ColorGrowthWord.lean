import ColorLamps

namespace TreeColors
noncomputable section
namespace Lamps

def clock : Nat → Rate
  | 0 => fun t => t+1
  | j+1 => fun t => repeatOp (fun x => clock j x + 1) t 1
def endTime : Word → Rate
  | [] => id
  | i::w => fun t => endTime w (clock i t)
def cuts (w : Word) := endTime w 0

theorem step (j t) : clock (j+1) (t+1) = clock j (clock (j+1) t) + 1 := rfl
theorem dawn (j) : clock j 0 = 1 := by cases j <;> rfl

theorem advance (w t) : endTime (inflate w) t + 1 = endTime w (t+1) := by
  induction w generalizing t with
  | nil => rfl
  | cons i w ih =>
    cases i with
    | zero => exact ih (t+1)
    | succ j => exact ih (clock j (clock (j+1) t))

theorem valid : measures true cuts := by
  refine ⟨rfl,fun i w => ?_⟩
  simp only [cuts,endTime,dawn,next,ite_true]
  exact (advance w 0).symm

theorem repeated (m i t) :
    endTime (List.replicate m i) t = repeatOp (clock i) m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,Vectors.turn]
    exact ih _

theorem sharp (n) :
    expense n = 2*repeatOp (clock (n+1)) (n+1) 0+1 := by
  rw [expense,goal,optimal valid,cuts,repeated]

theorem tick (i t) : t < clock i t := by
  induction i generalizing t with
  | zero => exact Nat.lt_succ_self _
  | succ i ih =>
    induction t with
    | zero => rw [dawn]; decide
    | succ t h => rw [step]; have := ih (clock (i+1) t); omega

theorem fast (i t) : 2*t+1 ≤ clock (i+1) t := by
  induction t with
  | zero => rw [dawn]; decide
  | succ t h => rw [step]; have := tick i (clock (i+1) t); omega

theorem grows (i) : Increases (clock (i+1)) := by
  apply increasesOfStep
  intro t
  rw [step]
  have := tick i (clock (i+1) t)
  omega

theorem dominates (i x t) (h : 2*x+1 ≤ t) :
    2*Vectors.finish i x+1 ≤ clock (i+1) t := by
  induction i generalizing x t with
  | zero =>
    have := fast 0 t
    simp only [Vectors.finish]
    omega
  | succ i ih =>
    have a (k) : 2*repeatOp (Vectors.finish i) k x + 1 ≤ clock (i+2) (x+k) := by
      induction k with
      | zero => exact fast _ _
      | succ k b =>
        have := ih _ _ b
        rw [repeatOp, ← Nat.add_assoc,step]
        exact Nat.le.step this
    have g := a (x+1)
    exact Nat.le_trans g (Ramsey.weak (grows _) (by omega))

theorem warmup (i j) : 2^j ≤ repeatOp (clock (i+1)) j 0+1 := by
  induction j with
  | zero => exact Nat.le_refl 1
  | succ j ih =>
    have := fast i (repeatOp (clock (i+1)) j 0)
    rw [Nat.pow_succ,repeatOp]
    omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < expense n := by
  have z : 2*n+2 ≤ 2^n := by
    induction h with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  have q := warmup n n
  have a := dominates n n (repeatOp (clock (n+1)) n 0) (by omega)
  have := Reactor.payoff h
  rw [sharp,repeatOp]
  omega
end Lamps

theorem sixtyFirstLarge : 256 ≤ sixtyFirstEntry :=
  Nat.le_trans sixtiethLarge (Nat.le_of_lt sixtyFirstWins)

namespace PlotScale
theorem sixtySecondJump : unit sixtyFirstEntry < sixtySecondEntry :=
  Lamps.lower (Nat.le_trans (by decide) sixtyFirstLarge)
end PlotScale

theorem sixtySecondWins : sixtyFirstEntry < sixtySecondEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) sixtyFirstLarge)) PlotScale.sixtySecondJump

end
end TreeColors
