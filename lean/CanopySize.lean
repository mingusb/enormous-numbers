import CanopyArrows
import CanopyStages

/-! Count the depth of the address construction without
evaluating any large address. This avoids an infeasible calculation. -/

namespace Canopy.Witness
noncomputable section

theorem space {k : Nat} (a : 16 ≤ k) : (k+k)*(k+k)+k ≤ 2^k := by
  induction a with
  | refl => decide
  | @step i h ih =>
    rw [Nat.pow_succ]
    have lo : 1 ≤ i := Nat.le_trans (by decide : 1 ≤ 16) h
    have n := Nat.mul_le_mul_right i h
    simp only [Nat.add_mul,Nat.mul_add,Nat.succ_mul,Nat.mul_succ] at ih ⊢
    omega

def joinCost (i j : Nat) := max i j + 5

theorem fits {x y i j} (h : x ≤ tower i 1) (q : y ≤ tower j 1) :
    pack x y ≤ tower (joinCost i j) 1 := by
  let k := tower (max i j + 4) 1
  have d : 16 ≤ k := Nat.le_trans (by decide : 16 ≤ tower 4 1)
    (more_height (Nat.le_add_left _ _) 1)
  have l : x ≤ k := Nat.le_trans h (more_height (by omega) 1)
  have r : y ≤ k := Nat.le_trans q (more_height (by omega) 1)
  exact Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add l r) (Nat.add_le_add l r)) l) (space d)

def height : Net → Nat
  | .equal d i j => joinCost 0 (joinCost d (joinCost i j))
  | .apply d f i j => joinCost 1 (joinCost d (joinCost f (joinCost i j)))
  | .after i j => joinCost 2 (joinCost i j)
  | .sum i j k => joinCost 3 (joinCost i (joinCost j k))
  | .product i j k => joinCost 4 (joinCost i (joinCost j k))
  | .probe i j => joinCost 5 (joinCost i j)
  | .deny p q => joinCost 6 (joinCost (height p) (height q))
  | .hide d i p => joinCost 7 (joinCost d (joinCost i (height p)))
  | .access d i j k p => joinCost 8 (joinCost d (joinCost i (joinCost j (joinCost k (height p)))))

theorem lengthBound (q) : port q ≤ tower (height q) 1 := by
  induction q <;> simp only [height,port] <;>
    repeat' first | assumption | apply fits | exact tower_high _ _

end
end Canopy.Witness
