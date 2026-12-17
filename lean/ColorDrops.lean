import ColorResolution

/-! The break/survive experiment. A floor is either safe or too high,
and safety is monotone. Height h means h+1 possible highest safe floors. -/
namespace TreeColors
noncomputable section
namespace Drops
open Desk

inductive Can : Nat → Nat → Nat → Prop where
  | done {e t} : Can e t 0
  | test {e t a b} : Can e t a → Can (e+1) t b → Can (e+1) (t+1) (a+b+1)

def reach : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | e+1, t+1 => reach e t + reach (e+1) t + 1

theorem limit {e t m} (p : Can e t m) : m ≤ reach e t := by
  induction p with
  | done => exact Nat.zero_le _
  | test _ _ i j => rw [reach];omega

theorem feasible {e t m} (a : m ≤ reach e t) : Can e t m := by
  induction t generalizing e m with
  | zero =>
    have z : reach e 0 = 0 := by cases e <;> rfl
    rw [show m=0 by omega]
    exact .done
  | succ t ih =>
    cases e with
    | zero =>
      have z : m=0 := Nat.eq_zero_of_le_zero a
      rw [z];exact .done
    | succ e =>
      by_cases l : m=0
      · rw [l];exact .done
      let x := min (m-1) (reach e t)
      let y := m-1-x
      rw [reach] at a
      have h : x ≤ reach e t := Nat.min_le_right _ _
      have g : y ≤ reach (e+1) t := by unfold y x;omega
      rw [show m=x+y+1 by unfold x y;omega]
      exact .test (ih h) (ih g)

theorem exactHeight {e t m} : Can e t m ↔ m ≤ reach e t :=
  ⟨limit,feasible⟩

theorem binary (e t) : reach e t < 2^t := by
  induction t generalizing e with
  | zero => cases e <;> exact Nat.zero_lt_one
  | succ t ih =>
    cases e with
    | zero => rw [reach];exact Nat.pow_pos (by decide)
    | succ e =>
      have l := ih e
      have u := ih (e+1)
      rw [reach,Nat.pow_succ]
      omega

theorem single (e t) : t ≤ reach (e+1) t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => rw [reach];omega

def coversAll (f n t) := ∀ m, Spectrum f n m → Can (n+1) t m
def price (f n) := minimum (coversAll f n)

theorem optimal (f n) :
    coversAll f n (price f n) ∧ ∀ k, coversAll f n k → price f n ≤ k := by
  obtain ⟨b,h⟩ := bounded f n
  exact minimumSpec ⟨b,fun m a => feasible (Nat.le_trans (h m a) (single n b))⟩

theorem towers {f n p v} (h : 256 ≤ n) (l : depth p ≤ n) (r : Solves f p n v) :
    Spectrum f n (2^v) := by
  let prep := Cmd.seq .dup (.seq (.call (.seq .reset .inc)) .swap)
  let loop := Cmd.seq (.loop (body (raise .inc))) .del
  have z : depth (Cmd.seq prep loop) ≤ 32 := by decide
  have a : Run f prep [v] [v,1] := .seq .dup (.seq (.call (.seq .reset .inc)) .swap)
  let double := fun x : Nat => x*2
  have b : Run f loop [v,1] [repeatOp double v 1] :=
    .seq (cycling (g:=double) (timesTwo f) _ _) .del
  have w (k) : repeatOp double k 1 = 2^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [repeatOp,ih,Nat.pow_succ]
  rw [w v] at b
  exact ⟨.seq p (.seq prep loop),by change max (depth p) (depth (.seq prep loop))+1 ≤ 2*n;omega,
    .seq r (.seq a b)⟩

theorem strict : Summit.Lift price := by
  intro f n h p v d a
  have r := limit ((optimal f n).1 _ (towers h d a))
  have e := binary (n+1) (price f n)
  exact Nat.lt_of_not_ge (fun l => Nat.not_le_of_gt (Nat.lt_of_le_of_lt r e)
    (Nat.pow_le_pow_right (by decide) l))

end Drops

end
end TreeColors
