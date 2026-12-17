import ColorDifferences

namespace TreeColors
noncomputable section
namespace Reset
open Vectors

def count (d t : Nat) := d*(2^t-1)+1
def clock (d : Nat) : Nat → Rate
  | 0 => fun t => t+1
  | r+1 => fun t => repeatOp (fun x => clock d r (x+1)) (count d t) t

theorem past (d r t) : t < clock d r t := by
  induction r generalizing t with
  | zero => exact Nat.lt_succ_self _
  | succ r ih =>
    rw [clock]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      (iterGE (f:=fun x => clock d r (x+1)) (fun x => Nat.lt_trans (Nat.lt_succ_self _) (ih _)) _ _)

theorem loop {f g : Rate} (step : ∀ a b, a ≤ b → f a ≤ g b) (grow : ∀ a, a < g a)
    {s t m k : Nat} (u : s ≤ t) (v : m ≤ k) : repeatOp f m s ≤ repeatOp g k t := by
  induction v with
  | refl =>
    induction m with
    | zero => exact u
    | succ m ih => exact step _ _ ih
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grow _))

theorem mono (d r) {s t} (u : s ≤ t) : clock d r s ≤ clock d r t := by
  induction r generalizing s t with
  | zero => exact Nat.succ_le_succ u
  | succ r ih =>
    rw [clock]
    exact loop (fun a b p => ih (Nat.succ_le_succ p))
      (fun a => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _)) u
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) u) _)))

theorem exactTime (d r t) : Peak (read d r t) (clock d r t) := by
  induction r generalizing t with
  | zero => simp [Peak,clock,read]
  | succ r ih =>
    let f := fun i => clock d r (i+1)
    let p := fun i j => read d r (i+1) j
    have real (k i) : Rewrite.Path p k i (repeatOp f k i) := by
      induction k generalizing i with
      | zero => exact .stay
      | succ k it => rw [turn];exact .via (ih (i+1)).1 (it _)
    have cost {k i j} (e : Rewrite.Path p k i j) : j ≤ repeatOp f k i := by
      induction e with
      | stay => exact Nat.le_refl _
      | @via k a b c u _ it =>
        rw [turn]
        exact Nat.le_trans it (loop (f:=f) (g:=f)
          (fun _ _ h => mono _ _ (Nat.succ_le_succ h))
          (fun _ => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _))
          ((ih (a+1)).2 b u) (Nat.le_refl k))
    rw [clock]
    constructor
    · rw [read]
      refine ⟨_,_,long d t,final t _,?_⟩
      rw [(counted d _).1]
      exact real _ _
    intro j e
    rw [read] at e
    obtain ⟨l,a,h,_,path⟩ := e
    exact Nat.le_trans (cost path) (loop (f:=f) (g:=f)
      (fun _ _ v => mono _ _ (Nat.succ_le_succ v))
      (fun _ => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _))
      (Nat.le_refl _) (Nat.succ_le_succ (lengthBound h)))

theorem sharp (n) : last n = clock n n n := by
  have q := exactTime n n n
  have e : Peak (read n n n) (last n) := hasPeak q.2 ⟨_,q.1⟩
  exact Nat.le_antisymm (q.2 _ e.1) (e.2 _ q.1)

theorem ample {d} (p : 0 < d) (r t) : finish r t ≤ clock d r t := by
  induction r generalizing t with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [finish,clock]
    apply loop _ _ (Nat.le_refl _)
    · exact Nat.succ_le_succ (Nat.le_trans (by have := Nat.lt_two_pow_self (n:=t);omega :
        t ≤ 2^t-1) (Nat.le_mul_of_pos_left _ p))
    · exact fun a b h => Nat.le_trans (ih a) (mono _ _ (Nat.le_succ_of_le h))
    exact fun _ => Nat.lt_trans (Nat.lt_succ_self _) (past _ _ _)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < last n := by
  rw [sharp]
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_lt_of_le (Reactor.payoff h) (ample (by omega) _ _))

end Reset

theorem fiftySecondLarge : 256 ≤ fiftySecondEntry :=
  Nat.le_trans fiftyFirstLarge (Nat.le_of_lt fiftySecondWins)

namespace PlotScale
theorem fiftyThirdJump : unit fiftySecondEntry < fiftyThirdEntry :=
  Reset.lower (Nat.le_trans (by decide) fiftySecondLarge)
end PlotScale

theorem fiftyThirdWins : fiftySecondEntry < fiftyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fiftySecondLarge)) PlotScale.fiftyThirdJump

end
end TreeColors
