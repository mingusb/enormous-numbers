import CanopyElevation
import CanopyEscape

namespace Canopy
noncomputable section

variable {b : Scale} {u : Jump} {x : Tree} {d i n : Nat}

theorem pointwise (u x) (d) (g : Nat → Tier d) :
    useAt u x d (fan d g) = .fork (fun k => useAt u x d (g k)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ j => exact ih (fun k => g k (start u j))

theorem staircase (u x) (d) : ∃ g : Nat → Tree,
    level u x (d+1) = .fork g ∧ g 0 = level u x d := by
  cases d with
  | zero => exact ⟨orbit 0 u x,rfl,rfl⟩
  | succ j =>
    exact ⟨_,pointwise u x (j+1) (orbit (j+1) (start u (j+1)) (start u j)),rfl⟩

theorem level_up (w : Growing b) (u x d n) :
    2 ^ run b (level u x d) n < run b (level u x (d+1)) n := by
  obtain ⟨g,h,e⟩ := staircase u x d
  rw [h,← e]
  exact across w g (Nat.zero_le n)

theorem level_tower (w : Growing b) (u x d n) :
    tower d (run b (u x) n) ≤ run b (level u x d) n := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d h =>
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h)
      (level_up w u x d n))

theorem crown_bound (w : Growing b) (h : d < run b (u x) n) :
    2 ^ run b (level u x d) n < run b (crown u x) n :=
  funded w (level u x) h

theorem all_levels (w : Growing b) (u x d) :
    ∀ n ≥ d, 2 ^ run b (level u x d) n < run b (crown u x) n :=
  fun _ l => across w _ l

theorem crown_above (w : Growing b) (u x n) :
    2 ^ run b (u x) n < run b (crown u x) n :=
  across w (level u x) (Nat.zero_le n)

end
end Canopy
