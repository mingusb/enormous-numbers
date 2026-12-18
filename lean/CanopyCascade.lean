import CanopyRadius

/-! Put the arithmetic comparison into the funding rule. Each
completed branch pays for the next, so it suffices to prove the
bound again with that branch's output as the new input. -/

namespace Canopy.Witness
open TreeColors (repeatOp)
noncomputable section

def cascade (x : Nat) := tower (W x+3) x

theorem cascade_gain (x) : x < cascade x :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (more_height
    (show 1 ≤ W x+3 from Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left _ _)) x)

variable {b : Scale} {n x k : Nat}

theorem chain {u : Nat → Scale} (w : ∀ i, Growing (u i))
    (l : port (advance giant)+1 ≤ n) (h : 2 ≤ x) (a : x < n) (k) :
    2 ≤ repeatOp cascade k x ∧ repeatOp cascade k x < batch (fun i => finish (u i)) n k := by
  induction k with
  | zero => exact ⟨h,a⟩
  | succ k ih =>
    let g i := finish (u i)
    have d (i) : Growing (g i) := raisedIncome (w i)
    have p := Nat.le_trans l (starts d n k)
    have c := (extremely (w k) p ih.1 ih.2).2
    have e := Nat.le_of_lt (Nat.lt_trans ih.2 ((w k).tall _))
    exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt (cascade_gain _)),
      Nat.lt_of_le_of_lt (tower_order _ e) c⟩

theorem invest_bound (w : Growing b) (l : port (advance giant)+1 ≤ n)
    (h : 2 ≤ x) (a : x < n) (f : Nat → Tree) :
    2 ^ repeatOp cascade n x < invest b (.fork f) n := by
  let g i := finish (invest b (f i))
  have d (i) : Growing (g i) := raisedIncome (invest_grows w _)
  have q := (chain (u:=fun i => invest b (f i)) (fun i => invest_grows w _) l h a n).2
  have e := more d n (Nat.le_of_lt ((d 0).tall n))
  exact Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt q) e))

def budget := reserve 0

attribute [local irreducible] fuel reserve budget

theorem invested (h : 2 ≤ x) (a : x < budget) :
    2 ^ repeatOp cascade budget x < reserve budget := by
  unfold reserve
  have c := Nat.lt_of_le_of_lt (atLeast running _ _) (centre running 0)
  cases e : core fuel with
  | tip => rw [e] at c; exact False.elim (Nat.lt_irrefl _ c)
  | fork f =>
    have l : port (advance giant)+1 ≤ budget := by unfold budget; exact fundedK
    exact invest_bound running l h a f

theorem long_run (x) (h : x ≤ k) : repeatOp cascade x x ≤ repeatOp cascade k x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ u => exact Nat.le_trans u (Nat.le_of_lt (cascade_gain _))

theorem massive (h : 2 ≤ x) (a : x < budget) :
    2 ^ (2 ^ repeatOp cascade x x) < value := by
  have c := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
    (long_run _ (Nat.le_of_lt a))) (invested h a)
  have s := Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) c) (income growing budget)
  unfold budget at s
  exact s

end
end Canopy.Witness
