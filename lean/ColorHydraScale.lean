import ColorHydra

/-! A uniform lower bound for the hydra clock. -/
namespace TreeColors
noncomputable section
namespace Hydra
open Head Vectors

def AtLeast (h : Head) (d : Nat) :=
  ∀ n t, n ≤ t → finish d n ≤ clock h t

theorem starts (h : Head) : AtLeast h 0 :=
  fun _ t l => Nat.lt_of_le_of_lt l (laterTime h t)

theorem growLevel {h d} (a : AtLeast h d) : AtLeast (grow h) (d+1) := by
  intro n t l
  have it (i : Nat) : repeatOp (finish d) i n ≤ repeatOp (clock h) i (t+1) := by
    induction i with
    | zero => exact Nat.le.step l
    | succ i ih => exact a _ _ ih
  have room (i j : Nat) (e : i ≤ j) :
      repeatOp (clock h) i (t+1) ≤ repeatOp (clock h) j (t+1) := by
    induction e with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (laterTime h _))
  exact Nat.le_trans (it (n+1)) (room _ _ (Nat.succ_le_succ l))

theorem dimension {m k} (l : m ≤ k) (n : Nat) : finish m n ≤ finish k n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step d e ih =>
    have u := iterGE (further d) n (finish d n)
    apply Nat.le_trans ih
    change finish d n ≤ repeatOp (finish d) (n+1) n
    rw [turn]
    exact Nat.le_trans (Nat.le_add_right _ _) u

theorem weaker {h m k} (l : m ≤ k) (p : AtLeast h k) : AtLeast h m :=
  fun n t u => Nat.le_trans (dimension l n) (p n t u)

theorem elevate (b : Head) {h d} (a : AtLeast h d) : AtLeast (lift b h) (d+1) := by
  induction b generalizing h d with
  | tip => exact growLevel a
  | grow b ih =>
    intro n t l
    have iter (k : Nat) : AtLeast (repeatOp (lift b) k h) (d+k) := by
      induction k with
      | zero => exact a
      | succ k u => exact ih u
    exact weaker (by omega : d+1 ≤ d+(t+1)) (iter (t+1)) n (t+1) (by omega)
  | fan f ih =>
    intro n t l
    exact ih t a n (t+1) (by omega)

theorem levels (b h : Head) (k : Nat) : AtLeast (repeatOp (lift b) k h) k := by
  induction k with
  | zero => exact starts h
  | succ k ih => exact elevate b ih

/-- Two nested ordinal constructors already contain an unbounded
diagonal of the finite-dimensional strategies. -/
theorem big (p b h : Head) (n t : Nat) (l : n ≤ t) :
    finish n n ≤ clock (lift (lift p b) h) t := by
  induction p generalizing b n t with
  | tip =>
    exact weaker (by omega : n ≤ t+1) (levels b h (t+1)) n (t+1) (by omega)
  | grow p ih => exact ih (repeatOp (lift p) t b) n (t+1) (by omega)
  | fan f ih => exact ih t b n (t+1) (by omega)

theorem atSummit {n : Nat} (h : 2 ≤ n) : finish n n ≤ clock summit n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at hk
  subst n
  exact big (crown k) tip tip (k+2) (k+3) (Nat.le.step (Nat.le_refl _))

theorem extra (r n : Nat) (h : 4 ≤ n) :
    arrows n (r+1) n < finish (r+3) n - n := by
  let t := repeatOp (finish (r+2)) n n
  have g := grows r
  have a : arrows n (r+1) n ≤ t := by
    have u := compareRepeats (grows (0+r)) (Vectors.scale h r 0)
      (by omega : 1 ≤ n) (Nat.le_refl _) n
    rw [Nat.zero_add] at u
    exact u
  have b : n ≤ t := longer g n (Nat.zero_le n)
  have c : t+t+1 ≤ finish (r+3) n := by
    rw [finish]
    exact double (r+1) t
  omega

theorem beats {n} (h : 4 ≤ n) : PlotScale.unit n < clock summit n - n := by
  have d := extra (n-3) n h
  rw [show n-3+3 = n by omega,show n-3+1 = n-2 by omega] at d
  exact Nat.lt_of_lt_of_le d (Nat.sub_le_sub_right (atSummit (by omega)) n)

theorem duration (k n : Nat) :
    bank (fun t => clock summit t - t) k n = repeatOp (clock summit) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [bank,turn]
    dsimp only
    rw [Nat.add_sub_of_le (Nat.le_of_lt (laterTime _ _))]
    exact ih _

theorem longBattle {n} (h : 4 ≤ n) : repeatOp PlotScale.unit n n < run n := by
  have b := PlotScale.manyBlocks (f:=fun t => clock summit t - t)
    (fun _ l => beats l) h (by omega : 0 < n)
  rw [duration] at b
  exact Nat.lt_of_lt_of_le b (lower _)

end Hydra

theorem ninthLarge : 64 ≤ ninthEntry :=
  Nat.le_trans eighthLarge (Nat.le_of_lt ninthWins)

namespace PlotScale

theorem tenthJump : repeatOp unit ninthEntry ninthEntry < tenthEntry :=
  Hydra.longBattle (Nat.le_trans (by decide : 4 ≤ 64) ninthLarge)

end PlotScale

theorem tenthWins : ninthEntry < tenthEntry :=
  Nat.lt_trans (PlotScale.steps (Nat.le_trans (by decide : 4 ≤ 64) ninthLarge)
    (Nat.lt_of_lt_of_le (by decide : 0 < 64) ninthLarge)) PlotScale.tenthJump

end
end TreeColors
