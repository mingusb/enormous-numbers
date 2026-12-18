import DovetailApplication

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

attribute [local irreducible] alphabet pools depth

theorem waitLegal (n : Nat) : legal (List.replicate n id) := by
  intro a h
  have e := (List.mem_replicate.mp h).2
  rw [e]
  exact initial List.mem_cons_self

theorem waitRuns (n : Nat) (s : Stack) : execute (List.replicate n id) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,execute,List.foldl_cons]
    exact ih

theorem Knows.padScript {n k d : Nat} (x : Knows.{0} n k) (e : k ≤ d) :
    ∃ p ∈ words alphabet d, request p = n := by
  obtain ⟨wire,⟨l,v,h,u⟩,w⟩ := x
  let pad := d - l.length
  let p : List Op := l ++ List.replicate pad id
  have g : p ∈ words alphabet d := by
    rw [memWords]
    refine ⟨?_,v.join (waitLegal pad)⟩
    rw [List.length_append,List.length_replicate]
    exact Nat.add_sub_of_le (Nat.le_trans h e)
  have a : execute p [] = [wire] := by rw [execAdd,waitRuns,u]
  have r : ∃ b : Nat, tag.{0} b = wire [] := ⟨n,(w []).symm⟩
  refine ⟨p,g,?_⟩
  rw [request,a]
  dsimp only
  rw [dite_eq_left r]
  exact Track.inj.{0} ((choose_spec r).trans (w []))

theorem Knows.allocates {n k : Nat} (x : Knows.{0} n k) (e : k ≤ depth) :
    ∃ p ∈ pages, request p = n := x.padScript e

theorem paid {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | e
    · rw [e]
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem covers {n : Nat} {l : List (List Op)} (h : ∃ p ∈ l, request p = n) :
    n < allocation l := by
  unfold allocation
  obtain ⟨p,h,rfl⟩ := h
  rw [Nat.add_comm]
  exact Nat.lt_succ_of_le (paid (List.mem_map_of_mem (f:=request) h))

/-- One verified script supplies a lower bound on the entire allocation.
No assumption that it is the largest contributor is needed. -/
theorem Knows.funded {n k : Nat} (x : Knows.{0} n k) (e : k ≤ depth) : n < width :=
  covers (l:=pages) (x.allocates e)

end
end Dovetail.Code
