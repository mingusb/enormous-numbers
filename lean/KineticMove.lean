import KineticSheets

namespace TreeColors.Relabel
open Classical Vectors Ideals
noncomputable section
variable {d e : Nat}

def relocation (f : Fin d → Fin e) (p : Poly d) : Poly e :=
  fun y => decide (∃ x, p x = true ∧ ∀ j,
    (∀ i, f i = j → x i = y j) ∧ ((¬∃ i, f i = j) → 0 = y j))

theorem relocate {f : Fin d → Fin e} (h : Injects f) (p : Poly d) :
    relocation f p = rename f p := by
  funext y
  unfold relocation rename
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨x,w,a⟩
    refine ⟨x,w,?_⟩
    funext j
    unfold send
    split
    next b => exact (a j).1 _ (choose_spec b)
    next b => exact (a j).2 b
  rintro ⟨x,w,rfl⟩
  refine ⟨x,w,fun j => ⟨?_,?_⟩⟩
  · intro i e
    have s : ∃ u, f u = j := ⟨i,e⟩
    rw [send,dite_eq_left s,h _ _ ((choose_spec s).trans e.symm)]
  intro v
  rw [send,dite_eq_right v]

end
end TreeColors.Relabel
