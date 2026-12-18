import CanopyStarter
import CanopyInvestment

namespace Canopy
noncomputable section

theorem fuel_step (k) : spark (fuel k) ≤ fuel (k+1) := by
  rw [fuel]
  exact Nat.le_trans (lit.order (Nat.le_add_left _ _)) (atLeast lit _ _)

theorem running : Growing fuel := by
  have a (k) := Nat.lt_of_lt_of_le (lit.tall (fuel k)) (fuel_step k)
  constructor
  · intro i
    induction i with
    | zero => exact Nat.zero_lt_succ _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (a i)
  intro i j h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (a _))

theorem awake : 32 ≤ fuel 2 :=
  Nat.le_trans (lit.order (fuel_step 0)) (fuel_step 1)

variable {b : Scale}

theorem raisedIncome (w : Growing b) : Growing (finish b) :=
  runs w _

theorem income (w : Growing b) (n) : 2 ^ b n < finish b n :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (atLeast w _ _))
    (mirror w (core b) n)

theorem firstIncome (w : Growing b) : 3 ≤ finish b 0 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ b 0 from w.tall 0)) (income w _)

theorem invest_grows (w : Growing b) (t) : Growing (invest b t) := by
  induction t with
  | tip => exact w
  | fork g ih => exact visits (g:=fun i => finish (invest b (g i))) fun i => raisedIncome (ih i)

theorem preserves (w : Growing b) (t) (n) : b n ≤ invest b t n := by
  induction t with
  | tip => exact Nat.le_refl _
  | fork f ih =>
    have e := earns (g:=fun i => finish (invest b (f i)))
      (fun i => raisedIncome (invest_grows w _)) (i:=0) (n:=n)
      (Nat.lt_of_le_of_lt (Nat.zero_le n) ((raisedIncome (invest_grows w _)).tall n))
    have h := Nat.lt_trans Nat.lt_two_pow_self (income (invest_grows w (f 0)) n)
    exact Nat.le_trans (ih 0) (Nat.le_of_lt
      (Nat.lt_trans h (Nat.lt_trans Nat.lt_two_pow_self e)))

theorem startup (w : Growing b) (t) : b 3 < invest b (.fork t) 0 := by
  let g := fun i => finish (invest b (t i))
  have a (i) : Growing (g i) := raisedIncome (invest_grows w _)
  have u : 3 ≤ g 0 0 := firstIncome (invest_grows w _)
  have h : b 3 < batch g 0 2 := by
    have l := Nat.lt_trans Nat.lt_two_pow_self (income (invest_grows w (t 1)) 3)
    exact Nat.lt_of_le_of_lt (preserves w _ _) (Nat.lt_of_lt_of_le l ((a 1).order u))
  have v := Nat.lt_of_lt_of_le h (more a 0 (show 2 ≤ g 0 0 by omega))
  exact Nat.lt_trans v (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)

theorem growing : Growing reserve := invest_grows running _

theorem funded_start : fuel 3 < reserve 0 := by
  unfold reserve
  have h := Nat.lt_of_le_of_lt (atLeast running _ _) (centre running 0)
  cases e : core fuel with
  | tip => rw [e] at h; exact False.elim (Nat.lt_irrefl _ h)
  | fork t => exact startup running t

end
end Canopy
