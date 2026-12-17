import CaucusDelete

namespace Caucus
open Classical
noncomputable section

theorem extremum (l : List Nat) (f : Nat → Nat) (h : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, f i ≤ f j := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨a,by simp,by simp⟩
    obtain ⟨i,b,c⟩ := ih e
    by_cases d : f a ≤ f i
    · refine ⟨a,by simp,?_⟩
      intro j z
      rcases List.mem_cons.mp z with rfl | y
      · exact Nat.le_refl _
      exact Nat.le_trans d (c j y)
    refine ⟨i,List.mem_cons_of_mem _ b,?_⟩
    intro j z
    rcases List.mem_cons.mp z with rfl | y
    · omega
    exact c j y

theorem frequent (b : Roster) (l : List Committee) (h : b ≠ []) :
    ∃ i ∈ b, ∀ j ∈ b, (seated l j).length ≤ (seated l i).length := by
  obtain ⟨i,a,v⟩ := extremum b (fun j => l.length - (seated l j).length) h
  refine ⟨i,a,?_⟩
  intro j c
  have u := v j c
  have t : (seated l j).length ≤ l.length := List.length_filter_le _ _
  omega

theorem cover (b : Roster) (l : List Committee) (k : Nat)
    (h : ∀ s ∈ l, ∃ i ∈ b, s i)
    (u : ∀ j ∈ b, (seated l j).length ≤ k) :
    l.length ≤ b.length * k := by
  induction b generalizing l with
  | nil =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons s l => simpa using h s (by simp)
  | cons i b ih =>
    let t := l.filter fun s => !decide (s i)
    have w : t.length ≤ b.length * k := by
      apply ih
      · intro s c
        have e : s ∈ l ∧ ¬ s i := by simpa [t] using c
        obtain ⟨j,d,a⟩ := h s e.1
        rcases List.mem_cons.mp d with rfl | y
        · exact (e.2 a).elim
        exact ⟨j,y,a⟩
      intro j c
      have m : t.Sublist l := List.filter_sublist
      exact Nat.le_trans (m.filter (fun s => decide (s j))).length_le
        (u j (List.mem_cons_of_mem _ c))
    have z : (seated l i ++ t).length = l.length := (List.filter_append_perm _ _).length_eq
    rw [List.length_append] at z
    rw [List.length_cons,Nat.succ_mul]
    have := u i (by simp)
    omega

theorem cube (t : Nat) : t^3 ≤ 3^t := by
  induction t with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n+3 =>
      have h := Nat.pow_le_pow_left (show 3*(n+3+1) ≤ 4*(n+3) by omega) 3
      rw [Nat.mul_pow,Nat.mul_pow] at h
      rw [Nat.pow_succ 3 (n+3)]
      omega

end
end Caucus
