import Cited
namespace SourceChecks
open Dovetail BoardTransfer.Frame
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

-- Aaronson, The Busy Beaver Frontier, Figure 1.  A = 0, B = 1.
def figure1 : Machine :=
  [(.go true true 1, .go true false 1), (.go true false 0, .halt)]

theorem sixth : run ⟨figure1,[]⟩ 5 ≠ none ∧ run ⟨figure1,[]⟩ 6 = none := by
  decide +kernel

-- Aaronson, Section 5.10. Column order A, B, C. The marked state is B.
def table : Machine :=
  [(.go true false 1, .go false true 1),
   (.go true true 0, .go false false 2),
   (.go true true 2, .go true true 0)]

theorem future (n : Nat) :
    ∃ l r, run ⟨table,[]⟩ (55+n) = some ⟨2,l,r⟩ ∧ ∀ x ∈ r, x = false := by
  induction n with
  | zero =>
    refine ⟨(List.replicate 6 true),[false,false],?_,?_⟩
    · decide +kernel
    · simp
  | succ n ih =>
    obtain ⟨l,r,h,blank⟩ := ih
    change ∃ _ _, run ⟨table,[]⟩ ((55+n)+1) = _ ∧ _
    rw [run,h]
    cases r with
    | nil => exact ⟨true::l,[],rfl, by simp⟩
    | cons x xs =>
      have f := blank x (by simp)
      subst x
      exact ⟨true::l,xs,rfl,fun y hy => blank y (by simp [hy])⟩

theorem last55 : last (history table) 1 54 := by
  constructor
  · unfold signal
    exact ⟨by decide +kernel,by decide +kernel⟩
  · intro u h
    by_contra hu
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 55 ≤ u by omega)
    obtain ⟨l,r,e,_⟩ := future n
    have t := h.2
    unfold BoardTransfer.Frame.history at t
    rw [e] at t
    cases t

theorem score55 : exitTime table 1 = 55 := by
  have upper : exitTime table 1 ≤ 55 := by
    exact exit_spec.mpr (fun t h => Nat.succ_le_succ (last55.2 _ h.1))
  exact Nat.le_antisymm upper (exit_spec.mp (Nat.le_refl _) 54 last55)

#print axioms sixth
#print axioms score55
end SourceChecks
