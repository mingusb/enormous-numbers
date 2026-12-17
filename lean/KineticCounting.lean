import KineticLine

/-! Independent check of the partition function. In a configuration 0 is
empty and k+1 is an occupant with bit mask k, including k = 0. -/
namespace Kinetic
noncomputable section

abbrev Pattern := List Nat

def allowed : Line → Pattern → Prop
  | [], [] => True
  | f :: l, a :: v =>
    a ≤ active f ∧ (a ≠ 0 → v.headD 0 = 0) ∧ allowed l v
  | _, _ => False

def pad : Line → Pattern → Pattern
  | [], v => v
  | _ :: _, v => 0 :: v

def arrangements : Line → List Pattern
  | [] => [[]]
  | f :: l =>
    ((arrangements l).map (0 :: ·)) ++
      (List.range (active f)).flatMap (fun b =>
        (arrangements l.tail).map (fun w => (b+1) :: pad l w))
termination_by l => l.length
decreasing_by all_goals simp <;> omega

theorem startsFree (l v) :
    v.headD 0 = 0 ∧ allowed l v ↔ ∃ w, allowed l.tail w ∧ v = pad l w := by
  cases l <;> cases v <;> simp [allowed,pad,List.headD]
  grind

theorem membership (l v) : v ∈ arrangements l ↔ allowed l v := by
  cases l with
  | nil => cases v <;> simp [arrangements,allowed]
  | cons f l =>
    rw [arrangements]
    simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range]
    cases v with
    | nil => simp [allowed]
    | cons a v =>
      rw [allowed]
      cases a with
      | zero =>
        simp only [List.cons.injEq,Nat.succ_ne_zero, true_and, false_and,
          Nat.zero_le, ne_eq, not_true_eq_false, false_implies]
        simpa using membership l v
      | succ k =>
        simp only [List.cons.injEq,Nat.zero_ne_add_one, Nat.succ.injEq, false_and,and_false,
          exists_false, false_or,Nat.succ_ne_zero,ne_eq, not_false_eq_true, true_implies]
        rw [startsFree]
        constructor
        · rintro ⟨b,h,w,m,rfl,e⟩
          exact ⟨h,w,(membership _ _).mp m,e.symm⟩
        rintro ⟨h,w,m,e⟩
        exact ⟨k,h,w,(membership _ _).mpr m,rfl,e.symm⟩
termination_by l.length
decreasing_by all_goals simp <;> omega

theorem listSize {α β : Type} (l : List α) (f : α → List β)
    (n) (e : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons,List.length_append,e,ih,List.length_cons,Nat.succ_mul];omega

theorem exactCount (l) : (arrangements l).length = total l := by
  cases l with
  | nil => rw [arrangements,total];rfl
  | cons f l =>
    rw [arrangements,total,List.length_append,List.length_map,exactCount l,
      listSize _ _ (total l.tail) (fun _ => by rw [List.length_map,exactCount l.tail]),List.length_range]
termination_by l.length
decreasing_by all_goals simp <;> omega

theorem uniqueRows {l : List α} (u : l.Nodup) (f : α → β)
    (v : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} d h => d (v a b h)) u

theorem distinct (l) : (arrangements l).Nodup := by
  cases l with
  | nil => simp [arrangements]
  | cons f l =>
    rw [arrangements,List.nodup_append]
    refine ⟨uniqueRows (distinct l) _ (fun _ _ e => (List.cons.inj e).2),?_,?_⟩
    · rw [List.Nodup,List.pairwise_flatMap]
      constructor
      · intro a _
        apply uniqueRows (distinct l.tail)
        intro x y e
        have q := (List.cons.inj e).2
        cases l <;> simp [pad] at q <;> exact q
      apply List.Pairwise.imp _ List.nodup_range
      intro i j d x h y w
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp w
      exact fun t => d (Nat.succ.inj (List.cons.inj t).1)
    intro x h y w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,s⟩ := List.mem_flatMap.mp w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp s
    simp
termination_by l.length
decreasing_by all_goals simp <;> omega

end
end Kinetic
