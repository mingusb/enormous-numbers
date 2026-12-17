import LocksAlgebra

namespace Locks
open Classical
noncomputable section

variable {m n : Nat} {r s : Rel}

def made (r : Rel) (n : Nat) := r ∈ build n

theorem made.raise (h : made r n) (w : n ≤ m) : made r m := by
  induction w with
  | refl => exact h
  | step _ ih =>
    unfold made at *
    rw [build]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ih))

theorem made.rev (h : made r n) : made (backwards r) (n+1) := by
  unfold made
  rw [build]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)))

theorem made.neg (h : made r n) : made (outside r) (n+1) := by
  unfold made
  rw [build]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))

theorem made.inter (h : made r n) (k : made s m) : made (meet r s) (max n m+1) := by
  unfold made
  rw [build]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h.raise (Nat.le_max_left _ _),
    List.mem_flatMap.mpr ⟨_,k.raise (Nat.le_max_right _ _),List.mem_cons_self⟩⟩)

theorem made.seq (h : made r n) (k : made s m) : made (through r s) (max n m+1) := by
  unfold made
  rw [build]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h.raise (Nat.le_max_left _ _),
    List.mem_flatMap.mpr ⟨_,k.raise (Nat.le_max_right _ _),by simp⟩⟩)

theorem baseRule (h : r ∈ base) : made r 0 := by
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or]

theorem eqRule : made Eq 0 := baseRule (by simp [base])
theorem leftRule : made left 0 := baseRule (by simp [base])
theorem rightRule : made right 0 := baseRule (by simp [base])

def anyEdge : Rel := fun _ _ => True

theorem anyRule : made anyEdge 3 := by
  have h := (eqRule.inter eqRule.neg).neg
  have t : outside (meet Eq (outside Eq)) = anyEdge := by
    funext x y
    simp [outside,meet,anyEdge]
  rw [t] at h
  exact h

theorem budgetSize : operations.length = 79 := by decide

end
end Locks
