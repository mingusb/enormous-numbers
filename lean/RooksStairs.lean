import RooksPlacement

namespace Rooks
open Classical
noncomputable section

/-- A point in the lowest occupied column bounds all undominated rows. -/
theorem firstColumn {g : Grid} (e : ∃ i j, g i j) :
    ∃ a b, g a b ∧ ∀ i j, g i j → b ≤ j := by
  obtain ⟨i,j,h⟩ := e
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    by_cases p : ∃ k l, l < j ∧ g k l
    · obtain ⟨k,l,u,v⟩ := p
      exact ih _ u k v
    exact ⟨i,j,h,fun k l q => Nat.le_of_not_gt (fun w => p ⟨k,l,w,q⟩)⟩

theorem boundedRows (g : Grid) : ∃ a, ∀ i j, frontier g i j → i < a := by
  by_cases h : ∃ i j, g i j
  · obtain ⟨a,b,e,w⟩ := firstColumn h
    refine ⟨a+1,?_⟩
    rintro i j ⟨u,v⟩
    by_cases t : a ≤ i
    · rw [← (v a b t (w _ _ u) e).1]
      exact Nat.lt_succ_self _
    omega
  exact ⟨0,fun i j v => False.elim (h ⟨_,_,v.1⟩)⟩

theorem finiteGrid (l : List Grid) : ∃ k, ∀ i j, board l i j → i < k := by
  induction l with
  | nil => exact ⟨0,by simp [board]⟩
  | cons g l ih =>
    obtain ⟨a,u⟩ := boundedRows g
    obtain ⟨b,v⟩ := ih
    refine ⟨max a b,?_⟩
    rintro i j ⟨f,t,w⟩
    rcases List.mem_cons.mp t with e|h
    · subst f
      exact Nat.lt_of_lt_of_le (u _ _ w) (Nat.le_max_left _ _)
    exact Nat.lt_of_lt_of_le (v _ _ ⟨_,h,w⟩) (Nat.le_max_right _ _)

theorem bounded (l : List Grid) : ∃ k, ∀ n, placement (board l) n → n ≤ k := by
  obtain ⟨k,h⟩ := finiteGrid l
  refine ⟨k,?_⟩
  rintro n ⟨r,c,u,_,s⟩
  have nodup : ((List.range n).map r).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
        fun i j p e => p (u _ _ (List.mem_range.mp i) (List.mem_range.mp j) e)))
  have sub : (List.range n).map r ⊆ List.range k := by
    intro j v
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp v
    exact List.mem_range.mpr (h _ _ (s _ (List.mem_range.mp m)))
  simpa only [List.length_map,List.length_range] using nodup.length_le_of_subset sub

theorem best (l : List Grid) :
    placement (board l) (packing (board l)) ∧
    ∀ m, placement (board l) m → m ≤ packing (board l) := by
  have z : placement (board l) 0 := ⟨id,id,by simp [separate]⟩
  obtain ⟨k,u⟩ := bounded l
  have e : ∃ n, placement (board l) n ∧ ∀ j, placement (board l) j → j ≤ n := by
    induction k with
    | zero => exact ⟨0,z,u⟩
    | succ k ih =>
      by_cases h : placement (board l) (k+1)
      · exact ⟨_,h,u⟩
      exact ih fun m b => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (u m b)
        (fun t => h (t ▸ b : placement (board l) k.succ)))
  rw [packing,dite_eq_left e]
  exact choose_spec e

theorem staircase {d : Nat} {g : Grid} {l : List Grid} (p : g ∈ l)
    (threshold : ∀ i j, g i j ↔ d ≤ i+j) :
    d+1 ≤ packing (board l) := by
  apply (best l).2
  refine ⟨id,fun i => d-i,fun _ _ _ _ h => h,?_,?_⟩
  · intro i j u v h
    dsimp only at h
    omega
  intro i h
  refine ⟨g,p,(threshold _ _).mpr (by simp; omega),?_⟩
  intro a b u v w
  have t := (threshold _ _).mp w
  simp only [id] at u v ⊢
  omega

end
end Rooks
