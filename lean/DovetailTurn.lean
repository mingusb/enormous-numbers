import DovetailFinal

namespace Dovetail

/-! A two-state lower bound for the settling round. Walk right across
a nonempty word of ones. At the first zero look left, erase the final
one, step right, then look left again. The erased bit now halts us. -/

def eraser (n : Nat) : Job :=
  ⟨[(.go false false 1,.go true true 0),(.halt,.go false true 0)],
   List.replicate n true⟩

theorem eraserCost (n : Nat) : (eraser n).cost = 2+n := by
  simp [Job.cost,eraser]

theorem eraserLegal (n : Nat) : (eraser n).valid := by
  simp [eraser,Job.valid,Action.legal]

theorem crossing (n k : Nat) :
    run (eraser (n+k)) n =
      some ⟨0,List.replicate n true,List.replicate k true⟩ := by
  induction n generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [run,show n+1+k = n+(k+1) by omega,ih,List.replicate_succ,List.replicate_succ]
    rfl

theorem eraserSteps (k : Nat) :
    run (eraser (k+1)) (k+1+3) ≠ none ∧ run (eraser (k+1)) (k+1+4) = none := by
  have e := crossing (k+1) 0
  rw [run.eq_2 _ (k+1+3),run.eq_2 _ (k+1+2),run.eq_2 _ (k+1+1),
    run.eq_2 _ (k+1),e,List.replicate_succ]
  exact ⟨(by intro h; cases h),rfl⟩

theorem twice {w : Nat} (h : 4 ≤ w) : 2*w ≤ finish w := by
  obtain ⟨k,rfl⟩ : ∃ k, w = k+4 := ⟨w-4,by omega⟩
  have bound : (eraser (k+1)).cost < k+4 := by rw [eraserCost]; omega
  have s : Stops (eraser (k+1)) := ⟨_,(eraserSteps k).2⟩
  have e := (cutoff.mp (Nat.le_refl (finish (k+4)))).2 _ (eraserLegal _) bound s
  apply Nat.le_of_not_gt
  intro lt
  apply (eraserSteps k).1
  apply still e
  rw [eraserCost]
  omega

end Dovetail
