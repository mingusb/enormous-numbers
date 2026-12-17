import TicketsStates

namespace Tickets
open Classical
noncomputable section

variable {f : Beacon} {t : Nat}

theorem firstFlash (h : f t) : f (delay f) ∧ ∀ i, f i → delay f ≤ i := by
  have proof : ∃ t, f t ∧ ∀ i, f i → t ≤ i := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases e : ∃ j, j < t ∧ f j
      · obtain ⟨j,r,p⟩ := e
        exact ih _ r p
      exact ⟨t,h,fun i a => Nat.le_of_not_lt fun b => e ⟨i,b,a⟩⟩
  rw [delay,dite_eq_left proof]
  exact choose_spec proof

theorem noFlash (h : ∀ t, ¬ f t) : delay f = 0 := by
  rw [delay,dite_eq_right]
  exact fun ⟨t,p,_⟩ => h t p

theorem readMax (l : List Nat) (x : Nat) :
    (l.foldl max x = x ∨ l.foldl max x ∈ l) ∧
    x ≤ l.foldl max x ∧ ∀ y ∈ l, y ≤ l.foldl max x := by
  induction l generalizing x with
  | nil => simp
  | cons z l ih =>
    obtain ⟨d,e,g⟩ := ih (max x z)
    rw [List.foldl_cons]
    refine ⟨?_,by omega,?_⟩
    · rcases d with d|d
      · rw [d]
        rcases Nat.le_total x z with k|k
        · rw [Nat.max_eq_right k]
          exact .inr List.mem_cons_self
        rw [Nat.max_eq_left k]
        exact .inl rfl
      exact .inr (List.mem_cons_of_mem _ d)
    intro y h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    exact g _ h

theorem available {l : List Beacon} (h : f ∈ l) : delay f ≤ supply l :=
  (readMax (l.map delay) 0).2.2 _ (List.mem_map.mpr ⟨f,h,rfl⟩)

theorem longest {l} (h : 0 < supply l) : ∃ f ∈ l, f (supply l) ∧ ∀ t, f t → supply l ≤ t := by
  have e := (readMax (l.map delay) 0).1.resolve_left (Nat.ne_of_gt h)
  obtain ⟨g,m,v⟩ := List.mem_map.mp e
  by_cases b : ∃ t, g t
  · obtain ⟨t,k⟩ := b
    refine ⟨g,m,?_⟩
    change delay g = supply l at v
    rw [← v]
    exact firstFlash k
  exact absurd ((noFlash (f:=g) fun t r => b ⟨t,r⟩).symm.trans v) (Nat.ne_of_lt h)

end
end Tickets
