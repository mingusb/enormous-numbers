import BinderySharp

namespace Bindery
open Classical
noncomputable section

theorem band {n : Nat} (p : 0 < n) : ∃ d, 2^d ≤ n ∧ n ≤ 2^(d+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : n = 0
    · exact ⟨0,by omega,by rw [a]; decide⟩
    obtain ⟨d,b,c⟩ := ih (by omega)
    by_cases q : n + 1 ≤ 2^(d+1)
    · exact ⟨d,by omega,q⟩
    exact ⟨d+1,by omega,by rw [Nat.pow_succ]; omega⟩

theorem cutoff (book : List Catalogue) : bounded (listed book) := by
  induction book with
  | nil => exact ⟨0,by simp [listed]⟩
  | cons f b ih =>
    obtain ⟨k,h⟩ := ih
    by_cases a : bounded f
    · obtain ⟨m,t⟩ := a
      refine ⟨max m k,?_⟩
      rintro i ⟨g,v,w,u⟩
      rcases List.mem_cons.mp v with rfl|z
      · exact Nat.lt_of_lt_of_le (t i u) (Nat.le_max_left _ _)
      exact Nat.lt_of_lt_of_le (h i ⟨_,z,w,u⟩) (Nat.le_max_right _ _)
    refine ⟨k,?_⟩
    rintro i ⟨g,v,w,u⟩
    exact h i ⟨_,(List.mem_cons.mp v).resolve_left (by rintro rfl; exact a w),w,u⟩

def names (b : List Catalogue) (a : List Nat) :=
  a.Nodup ∧ ∀ i, i ∈ a ↔ listed b i

variable {b : List Catalogue} {a l : List Nat} {n m d : Nat}

theorem index (b) : ∃ a, names b a := by
  obtain ⟨k,u⟩ := cutoff b
  refine ⟨(List.range k).filter (fun i => decide (listed b i)),
    List.nodup_range.sublist List.filter_sublist,?_⟩
  intro i
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨u i h,h⟩⟩

theorem names.same (x : names b a) (y : names b l) : a.length = l.length :=
  Nat.le_antisymm (x.1.length_le_of_subset (fun i h => (y.2 i).mpr ((x.2 i).mp h)))
    (y.1.length_le_of_subset (fun i h => (x.2 i).mpr ((y.2 i).mp h)))

theorem floorCost (u : names b a) (w : feasible b n) (d) :
    (d+1)*a.length ≤ n + 2^d := by
  obtain ⟨l,h,e,v⟩ := w
  rw [u.same ⟨h,e⟩]
  rcases v with ⟨rfl,_⟩|⟨t,r,s⟩
  · simp
  rw [← r,← s]
  exact line _ _

theorem optimum (b) : feasible b (minimum b) ∧ ∀ m, feasible b m → minimum b ≤ m := by
  have ok : ∃ n, feasible b n ∧ ∀ m, feasible b m → n ≤ m := by
    obtain ⟨a,u⟩ := index b
    by_cases e : a = []
    · exact ⟨0,⟨a,u.1,u.2,.inl ⟨e,rfl⟩⟩,fun _ _ => Nat.zero_le _⟩
    obtain ⟨d,p,q⟩ := band (List.length_pos_iff.mpr e)
    obtain ⟨t,j,k⟩ := onLine d p q
    exact ⟨_,⟨a,u.1,u.2,.inr ⟨t,j,rfl⟩⟩,fun m w => by
      have : (d+2)*a.length ≤ m + 2^(d+1) := floorCost u w (d+1)
      omega⟩
  rw [minimum,dite_eq_left ok]
  exact choose_spec ok

theorem sharp (u : names b a) (p : 2^d ≤ a.length) (q : a.length ≤ 2^(d+1)) :
    minimum b + 2^(d+1) = (d+2)*a.length := by
  obtain ⟨t,h,e⟩ := onLine d p q
  have a₁ := (optimum b).2 (copies t) ⟨_,u.1,u.2,.inr ⟨_,h,rfl⟩⟩
  have a₂ : (d+2)*a.length ≤ minimum b + 2^(d+1) := floorCost u (optimum b).1 (d+1)
  omega

end
end Bindery
