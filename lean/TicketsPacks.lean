import TicketsClasses

namespace Tickets
open Classical
noncomputable section

def choices : Nat → List Word
  | 0 => [[]]
  | n+1 => choices n ++ (choices n).map (List.cons n)

variable {n : Nat} {u v : Word}

theorem count (n) : (choices n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choices,List.length_append,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem sound (a : u ∈ choices n) : readable n u := by
  induction n generalizing u with
  | zero =>
    rw [choices,List.mem_singleton] at a
    simp [a,readable]
  | succ n ih =>
    rw [choices,List.mem_append,List.mem_map] at a
    rcases a with a|⟨v,h,rfl⟩
    · exact ⟨(ih a).1,fun i t => Nat.lt_succ_of_lt ((ih a).2 i t)⟩
    have c := ih h
    exact ⟨List.nodup_cons.mpr ⟨fun z => Nat.lt_irrefl _ (c.2 n z),c.1⟩,
      fun i t => (List.mem_cons.mp t).elim
        (fun q => q.symm ▸ Nat.lt_succ_self n) (fun q => Nat.lt_succ_of_lt (c.2 i q))⟩

theorem complete (n) (w : Word) : ∃ v ∈ choices n, ∀ i, i ∈ v ↔ i < n ∧ i ∈ w := by
  induction n with
  | zero => exact ⟨[],by simp [choices],by simp⟩
  | succ n ih =>
    obtain ⟨v,h,a⟩ := ih
    rw [choices]
    by_cases b : n ∈ w
    · refine ⟨n::v,List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩),?_⟩
      intro i
      rw [List.mem_cons,a]
      by_cases c : i = n
      · subst i
        simp [b]
      exact ⟨fun x => ⟨by omega,(x.resolve_left c).2⟩,fun x => .inr ⟨by omega,x.2⟩⟩
    refine ⟨v,List.mem_append_left _ h,?_⟩
    intro i
    rw [a]
    by_cases c : i = n
    · subst i
      simp [b]
    exact ⟨fun x => ⟨by omega,x.2⟩,fun x => ⟨by omega,x.2⟩⟩

theorem different (n) : (choices n).Pairwise (fun u v => ¬ agree u v) := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices,List.pairwise_append,List.pairwise_map]
    refine ⟨ih,?_,?_⟩
    · apply List.Pairwise.imp_of_mem _ ih
      intro a b x y z e
      apply z
      intro i
      by_cases k : i = n
      · subst i
        exact iff_of_false (fun t => Nat.lt_irrefl _ ((sound x).2 _ t))
          (fun t => Nat.lt_irrefl _ ((sound y).2 _ t))
      simpa only [List.mem_cons,k,false_or] using e i
    intro a x b y e
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp y
    exact Nat.lt_irrefl _ ((sound x).2 n ((e n).mpr List.mem_cons_self))

end
end Tickets
