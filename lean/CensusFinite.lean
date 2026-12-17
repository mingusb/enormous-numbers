import CensusCompact

namespace Census
open Classical
noncomputable section

def covered (C : Test → Prop) := ∃ l : List Test, ∀ p, C p → p ∈ l

theorem finiteReach (l : List Test) :
    ∃ n, ∀ p ∈ l, localTest p → ∀ z i, n ≤ i → ¬ labels p z i := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨m,h⟩ := ih
    by_cases u : localTest p
    · obtain ⟨n,t⟩ := compact u
      refine ⟨n+m,?_⟩
      intro q g a z i w
      rcases List.mem_cons.mp g with e | e
      · subst q
        exact fun b => b (t _ _ fun j jn => by
          unfold switchAt
          rw [ite_eq_right (by omega : ¬ i = j)])
      exact h q e a _ _ (by omega)
    exact ⟨m,fun q g a => h q ((List.mem_cons.mp g).resolve_left fun e => u (e ▸ a)) a⟩

theorem sampleBound {C} (f : covered C) : ∃ k, ∀ n, shattered C n → n ≤ k := by
  obtain ⟨l,h⟩ := f
  obtain ⟨k,w⟩ := finiteReach l
  refine ⟨k,?_⟩
  rintro n ⟨s,u,v⟩
  obtain ⟨r,⟨p,z,c,q,t⟩,a⟩ := v (fun _ => true)
  have b (i) (e : i < n) : s i < k := by
    apply Nat.lt_of_not_ge
    intro j
    exact w p (h p c) q z _ j ((t _).mp ((a i e).mpr rfl))
  have nodup : ((List.range n).map s).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
      fun x y d g => d (u _ _ (List.mem_range.mp x) (List.mem_range.mp y) g)
  have sub : (List.range n).map s ⊆ List.range k := by
    intro y e
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (b i (List.mem_range.mp t))
  simpa only [List.length_map,List.length_range] using nodup.length_le_of_subset sub

theorem attained {C n} (c : covered C) (p : shattered C n) :
    shattered C (dimension C) ∧ ∀ m, shattered C m → m ≤ dimension C := by
  obtain ⟨k,q⟩ := sampleBound c
  have h : ∃ i, shattered C i ∧ ∀ m, shattered C m → m ≤ i := by
    clear c
    induction k with
    | zero => exact ⟨n,p,fun m a => Nat.le_trans (q m a) (Nat.zero_le _)⟩
    | succ k ih =>
      by_cases s : shattered C (k+1)
      · exact ⟨_,s,q⟩
      apply ih
      intro i a
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (q i a) (fun e => s (e ▸ a : shattered C k.succ)))
  rw [dimension,dite_eq_left h]
  exact choose_spec h

end
end Census
