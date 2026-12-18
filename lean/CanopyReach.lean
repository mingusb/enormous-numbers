import CanopyDescent
import CanopyPay
import CanopyAddress

namespace Canopy
open Classical
noncomputable section

variable {u b : Scale} {r : Edge} {p x y m n i : Nat}

theorem restored (a : Acc r x) : descend r x = .fork (fun j =>
    if r (chosen x j) x then descend r (chosen x j) else .tip) := by
  unfold descend
  rw [dite_eq_left a]
  cases a with
  | intro x h =>
    change Tree.fork (fun j => if e : r (chosen x j) x then
      unfoldAt (h (chosen x j) e) else .tip) = _
    congr 1
    funext j
    by_cases e : r (chosen x j) x
    · rw [dite_eq_left e,ite_eq_left e,dite_eq_left (h _ e)]
    rw [dite_eq_right e,ite_eq_right e]

theorem atLeast (w : Growing b) (t) (n) : b n ≤ run b t n := by
  induction t with
  | tip => exact Nat.le_refl _
  | fork g ih => exact Nat.le_trans (ih 0) (Nat.le_of_lt (inside w g (Nat.zero_le n)))

theorem followsEdge (w : Growing b) (a : Acc r x) (d : r (chosen x i) x) (l : i ≤ n) :
    2 ^ run b (descend r (chosen x i)) n < run b (descend r x) n := by
  have e := across w (fun j => if r (chosen x j) x then descend r (chosen x j) else .tip) l
  rw [ite_eq_left d] at e
  rw [restored a]
  exact e

def tower : Nat → Nat → Nat
  | 0, k => k
  | h+1, k => 2 ^ tower h k

theorem vertical (w : Growing b) (g : Nat → Tree) (h : i ≤ n)
    (a : m ≤ run b (g i) n) : 2 ^ m < run b (.fork g) n :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) a) (across w g h)

theorem reflected (w : Growing b) (t q) (h : port q+1 < run b t n)
    (l : p ≤ n) (d : x ≤ n) :
    tower 3 (run b (descend (edges (run b t) q p) x) n) < run b (reflect b t) n := by
  have c := across w (descend (edges (run b t) q p)) d
  have e := vertical w (fun j => Tree.fork (descend (edges (run b t) q j))) l (Nat.le_of_lt c)
  have a := funded w (ahead t (forest (run b t))) (i:=port q+1) h
  rw [ahead,forest,plugged] at a
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt e)) a

theorem mirror (w : Growing b) (t n) :
    2 ^ run b t n < run b (reflect b t) n :=
  across w (ahead t (forest (run b t))) (i:=0) (Nat.zero_le n)

end
end Canopy
