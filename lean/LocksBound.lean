import LocksPermutations

namespace Locks
open Classical
noncomputable section

variable {l : List Gate} {n : Nat} {f : Motion}

def limits (l : List Gate) (n : Nat) := ∀ i j, allowed l i j → i < n ∧ j < n

theorem limited (l : List Gate) : ∃ n, limits l n := by
  induction l with
  | nil => exact ⟨0,by simp [limits,allowed]⟩
  | cons g l ih =>
    obtain ⟨k,d⟩ := ih
    by_cases h : ∃ j, localTo g j
    · obtain ⟨m,u⟩ := h
      refine ⟨max m k,?_⟩
      rintro i j ⟨p,v,w,a⟩
      rcases List.mem_cons.mp v with rfl|z
      · have := u i j a
        omega
      have := d i j ⟨_,z,w,a⟩
      omega
    refine ⟨k,?_⟩
    rintro i j ⟨p,v,w,a⟩
    rcases List.mem_cons.mp v with rfl|z
    · exact absurd w h
    exact d i j ⟨_,z,w,a⟩

theorem confined (u : limits l n) (v : reachable l f) : acts n f := by
  induction v with
  | initial => exact ⟨fun _ _ e => e,fun _ _ => rfl⟩
  | move _ w ih => exact ih.swap (u _ _ w).1 (u _ _ w).2

theorem enumeration (l) : ∃ a, exactList l a ∧ order l = a.length := by
  obtain ⟨n,d⟩ := limited l
  have h : ∃ a, exactList l a := by
    refine ⟨(arrangements n).filter fun f => decide (reachable l f),
      (noRepeat n).sublist List.filter_sublist,?_⟩
    intro f
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun v => ⟨(all _ _).mpr (confined d v),v⟩⟩
  rw [order,dite_eq_left h]
  exact ⟨_,choose_spec h,rfl⟩

theorem upper (d : limits l n) : order l ≤ factorial n := by
  obtain ⟨a,u,e⟩ := enumeration l
  rw [e,← many]
  exact u.1.length_le_of_subset fun _ m => (all _ _).mpr (confined d ((u.2 _).mp m))

def complete (l : List Gate) (n : Nat) := ∀ i j, i < n → j < n → allowed l i j

theorem realize (u : complete l n) (v : f ∈ arrangements n) : reachable l f := by
  induction n generalizing f with
  | zero =>
    rw [arrangements,List.mem_singleton] at v
    rw [v]
    exact .initial
  | succ n ih =>
    obtain ⟨j,r,t⟩ := List.mem_flatMap.mp v
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp t
    have b : complete l n := fun i j a b => u i j (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b)
    exact .move (ih b k) (u _ _ (Nat.lt_succ_self _) (List.mem_range.mp r))

theorem lower (d : complete l n) : factorial n ≤ order l := by
  obtain ⟨a,u,e⟩ := enumeration l
  rw [e,← many]
  exact (noRepeat n).length_le_of_subset fun _ m => (u.2 _).mpr (realize d m)

theorem exactOrder (u : complete l n) (v : limits l n) : order l = factorial n :=
  Nat.le_antisymm (upper v) (lower u)

theorem enough {n} (h : 1 ≤ n) : n ≤ factorial n := by
  cases n with
  | zero => omega
  | succ n =>
    have pos (k) : 0 < factorial k := by
      induction k with
      | zero => exact Nat.zero_lt_succ _
      | succ k t => exact Nat.mul_pos (Nat.zero_lt_succ _) t
    exact Nat.le_mul_of_pos_right _ (pos n)

end
end Locks
