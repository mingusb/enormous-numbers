import CaucusVotes

namespace Caucus
open Classical
noncomputable section

attribute [local irreducible] rounds

def turnOut (p : Vote) :=
  if h : ∃ l, electorate p l then (choose h).length else 0

theorem offered : size 0 := by
  have h : 0 < rounds := by rw [rounds]; exact Nat.pow_pos (by decide)
  exact ⟨_,[],(always 0).against.later h,⟨List.nodup_nil,by simp⟩,rfl⟩

theorem achieved : size population ∧ ∀ k, size k → k ≤ population := by
  obtain ⟨b,h⟩ := finite rounds
  let xs := select (b.map turnOut) size
  have inList {k} (g : size k) : k ∈ xs := by
    refine selected.mpr ⟨?_,g⟩
    obtain ⟨p,l,a,e,rfl⟩ := g
    refine List.mem_map.mpr ⟨p,h _ a,?_⟩
    have w : ∃ s, electorate p s := ⟨_,e⟩
    rw [turnOut,dite_eq_left w]
    have t := choose_spec w
    exact (List.perm_ext_iff_of_nodup t.1 e.1 |>.mpr
      fun i => (t.2 i).trans (e.2 i).symm).length_eq
  have u : xs ≠ [] := List.ne_nil_of_mem (inList offered)
  have a : ∃ m, size m ∧ ∀ k, size k → k ≤ m :=
    ⟨xs.max u,(selected.mp (List.max_mem u)).2,fun _ g => List.le_max_of_mem (inList g)⟩
  rw [population,dite_eq_left a]
  exact choose_spec a

theorem interval {p : Vote} {m n : Nat} (b : ballot rounds p)
    (h : ∀ i, i ≤ m → p (delegate i)) (u : ∀ i, p (delegate i) → i ≤ n) :
    m < population := by
  let l := select (List.range (n+1)) (fun i => p (delegate i))
  have e : electorate p l := by
    refine ⟨List.Pairwise.filter _ List.nodup_range,?_⟩
    exact fun i => selected.trans ⟨And.right,fun z => ⟨List.mem_range.mpr (Nat.lt_succ_of_le (u _ z)),z⟩⟩
  have v : List.range (m+1) ⊆ l := fun i w => (e.2 i).mpr (h i (Nat.le_of_lt_succ (List.mem_range.mp w)))
  have t := List.nodup_range.length_le_of_subset v
  rw [List.length_range] at t
  exact Nat.le_trans t (achieved.2 _ ⟨p,l,b,e,rfl⟩)

end
end Caucus
