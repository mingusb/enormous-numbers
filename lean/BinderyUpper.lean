import BinderyEdge

namespace Bindery
open Classical
noncomputable section

variable {b : List Catalogue} {a : List Nat} {n k : Nat}

theorem successive (p : 1 ≤ n) : ∃ t, files t = n ∧ copies t ≤ n*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      exact ⟨.single,rfl,by simp [copies]⟩
    obtain ⟨l,x,y⟩ := ih (by omega)
    refine ⟨.fuse l .single,by rw [files,files,x],?_⟩
    rw [copies,copies,x,files,Nat.succ_mul,Nat.mul_succ]
    omega

theorem upper (h : ∀ i, listed b i → i < k) : minimum b ≤ k*k := by
  obtain ⟨a,z⟩ := index b
  have d : a.length ≤ k := by
    rw [← List.length_range (n:=k)]
    exact z.1.length_le_of_subset fun i v => List.mem_range.mpr (h i ((z.2 _).mp v))
  by_cases e : a = []
  · exact Nat.le_trans ((optimum b).2 0 ⟨a,z.1,z.2,.inl ⟨e,rfl⟩⟩) (Nat.zero_le _)
  obtain ⟨t,p,q⟩ := successive (List.length_pos_iff.mpr e)
  exact Nat.le_trans ((optimum b).2 _ ⟨_,z.1,z.2,.inr ⟨_,p,rfl⟩⟩)
    (Nat.le_trans q (Nat.mul_le_mul d d))

theorem forced {d} (u : included b n) (h : 2^d+2 ≤ n) :
    d*2^d + 2*(d+1) ≤ minimum b := by
  have a := Nat.le_trans (Nat.mul_le_mul_left (d+1) h) (copiesAtLeast u d)
  rw [Nat.mul_add,Nat.succ_mul] at a
  omega

end
end Bindery
