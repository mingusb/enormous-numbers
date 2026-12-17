import DistancesFinite

namespace Distances
open Classical
noncomputable section

theorem wheel {k} (u : 0 < k) (r : ∀ d, rare pattern d → d < k) :
    proper pattern k (fun i => i%k) := by
  refine ⟨fun i => Nat.mod_lt i u,?_⟩
  intro i d v s h
  have w := r d s
  have m := Nat.mod_add_div i k
  have n := Nat.mod_add_div (i+d) k
  change i%k = (i+d)%k at h
  have z : i/k < (i+d)/k := by
    apply Nat.lt_of_not_ge
    intro a
    have := Nat.mul_le_mul_left k a
    omega
  have t := Nat.mul_le_mul_left k z
  rw [Nat.mul_succ] at t
  omega

theorem optimum :
    (∃ c, proper pattern palette c) ∧ ∀ j c, proper pattern j c → palette ≤ j := by
  obtain ⟨k,h⟩ := cut
  have u : ∃ n c, proper pattern n c :=
    ⟨k+1,_,wheel (Nat.succ_pos _) (fun d v => Nat.lt_succ_of_lt (h d v))⟩
  have best : ∃ n, (∃ c, proper pattern n c) ∧ ∀ j c, proper pattern j c → n ≤ j := by
    obtain ⟨n,a⟩ := u
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases p : ∃ j, j < n ∧ ∃ c, proper pattern j c
      · obtain ⟨j,t,v⟩ := p
        exact ih j t v
      exact ⟨n,a,fun j c h => Nat.le_of_not_gt (fun v => p ⟨j,v,c,h⟩)⟩
  rw [palette,chromatic,dite_eq_left best]
  exact choose_spec best

theorem span {d : Nat} (u : ∀ i, 0 < i → i ≤ d → rare pattern i) : d < palette := by
  obtain ⟨c,h,v⟩ := optimum.1
  have sep (i j : Nat) (b : j ≤ d) (a : i < j) : c i ≠ c j := by
    have m := v i (j-i) (by omega) (u _ (by omega) (by omega))
    rw [show i+(j-i) = j from by omega] at m
    exact m
  have dis : ((List.range (d+1)).map c).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ q r
    exact sep i j (Nat.le_of_lt_succ (List.mem_range.mp q)) r
  have sub : (List.range (d+1)).map c ⊆ List.range palette := by
    intro j v
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp v
    exact List.mem_range.mpr (h i)
  have m := dis.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at m
  exact m

end
end Distances
