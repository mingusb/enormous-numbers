import ColorNames

namespace TreeColors
noncomputable section
namespace KeySet
open Ramsey

theorem room {l : List Nat} {k} {f : Rate} (b : ∀ i, i < k → f i ∈ l)
    (u : ∀ i j, i < k → j < k → f i = f j → i = j) : k ≤ l.length := by
  induction k generalizing f l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := b k (Nat.lt_succ_self _)
    have t : k ≤ (l.erase (f k)).length := by
      apply ih (f:=f)
      · intro i e
        have d : f i ≠ f k := fun z => Nat.ne_of_lt e (u i k (by omega) (by omega) z)
        exact (List.mem_erase_of_ne d).mpr (b i (by omega))
      exact fun i j a p => u i j (by omega) (by omega)
    have z := List.length_pos_of_mem h
    rw [List.length_erase_of_mem h] at t
    omega

theorem constant {n r N C} (p : 0 < r) (b : ∀ w, C w < n)
    (h : Found n r N C) : Large n r N C := by
  obtain ⟨f,a,c,I,g⟩ := h
  let shift := fun (i j : Nat) => i+j
  have step (i) : Increases (shift i) := fun _ _ t => Nat.add_lt_add_left t _
  have bound {i} (t : i < n+1) : shift i (r-1) < demand n r f := by
    unfold shift demand;omega
  have miss (m) (l : m < r) : ¬ I m := by
    intro e
    let A := fun i => Label r C (f ∘ shift i)
    have d : n+1 ≤ (List.range n).length := by
      apply room (f:=A)
      · exact fun _ _ => List.mem_range.mpr (b _)
      intro i j v w z
      have u := (g _ _ (step i) (step j) (bound v) (bound w)).mp z m l e
      exact Nat.add_right_cancel u
    rw [List.length_range] at d
    omega
  refine ⟨f,a,c,Label r C (f ∘ shift 0),?_⟩
  intro z t w
  exact (g _ _ t (step 0) w (bound (Nat.succ_pos _))).mpr
    (fun _ l s => False.elim (miss _ l s))

theorem embeds {n r} (a : 0 < n) (b : 0 < r) :
    Ramsey.run n r n ≤ run n r := by
  obtain ⟨C,h,e⟩ := (Ramsey.exactRun (n:=n) b a).1
  exact (exactRun b).2 _ ⟨C,fun p => e (constant b h p)⟩

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n n :=
  Nat.lt_of_lt_of_le (Vectors.above _ h) (Nat.le_trans
    (Ramsey.fromVector (by omega : 0 < n) (by omega : 2 ≤ n))
    (embeds (by omega : 0 < n) (by omega : 0 < n)))

end KeySet

theorem twentySixthLarge : 256 ≤ twentySixthEntry :=
  Nat.le_trans twentyFifthLarge (Nat.le_of_lt twentySixthWins)

namespace PlotScale
theorem twentySeventhJump : unit twentySixthEntry < twentySeventhEntry :=
  KeySet.lower (Nat.le_trans (by decide : 4 ≤ 256) twentySixthLarge)
end PlotScale

theorem twentySeventhWins : twentySixthEntry < twentySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentySixthLarge)) PlotScale.twentySeventhJump


end
end TreeColors
