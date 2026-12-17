import ColorCancellation

namespace TreeColors
noncomputable section
namespace Series

/-- There is no nonzero integer polynomial relation, even without the
normalization on the smallest exponent of X. -/
theorem transcendence (p : List Term) (c : Term → Int) (a : p ≠ []) (b : p.Nodup)
    (l : ∀ m ∈ p, c m ≠ 0) : ∃ k, coeff p c k ≠ 0 := by
  obtain ⟨m,t⟩ := List.exists_mem_of_ne_nil p a
  obtain ⟨u,⟨v,g,e⟩,h⟩ := naturalsLeast (fun i => ∃ x ∈ p, x.1 = i) ⟨_,m,t,rfl⟩
  have q (x : Term) (j : x ∈ p) : u ≤ x.1 := h _ ⟨x,j,rfl⟩
  let down (x : Term) : Term := (x.1-u,x.2)
  let up (x : Term) : Term := (x.1+u,x.2)
  have inv (x : Term) (j : x ∈ p) : up (down x) = x :=
    Prod.ext (Nat.sub_add_cancel (q x j)) rfl
  obtain ⟨d,r⟩ := Machine.boundOn p (fun x i => x.2 = i) (fun _ _ _ s z => s.symm.trans z)
  have f : Fits (p.length+d) (p.map down) (c ∘ up) := by
    refine ⟨?_,by rw [List.length_map];omega,⟨_,List.mem_map_of_mem g,?_⟩,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ b
      intro x y j k s w
      exact s ((inv x j).symm.trans ((congrArg up w).trans (inv y k)))
    · exact Nat.sub_eq_zero_of_le (Nat.le_of_eq e)
    intro y t
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp t
    rw [Function.comp_apply,inv x j]
    exact ⟨Nat.le_trans (r x j _ rfl) (Nat.le_add_left ..),l x j⟩
  obtain ⟨k,_,z⟩ := detects f
  refine ⟨k+u,fun eq => z (Eq.trans ?_ eq)⟩
  unfold coeff
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x j
  simp only [Function.comp_apply,inv x j,part,down]
  have := q x j
  simp only [show x.1-u ≤ k ↔ x.1 ≤ k+u by omega,show k-(x.1-u)=k+u-x.1 by omega]

end Series

end
end TreeColors
