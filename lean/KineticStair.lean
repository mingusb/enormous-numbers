import KineticClosed

namespace Kinetic
open Classical TreeColors
noncomputable section

theorem crownExt {a b : Crown} (h : ∀ u, childOf u a ↔ childOf u b) : a = b := by
  obtain ⟨x,rfl⟩ := wrapEvery a
  obtain ⟨y,rfl⟩ := wrapEvery b
  apply wrapped.mpr
  cases x with
  | mk A f =>
    cases y with
    | mk B g =>
      rw [twin]
      have m (t) := (wrappedEdge t _).symm.trans ((h (wrap t)).trans (wrappedEdge _ _))
      constructor
      · intro i
        exact (m (f i)).mp ⟨i,twinSelf _⟩
      intro j
      obtain ⟨i,q⟩ := (m (g j)).mpr ⟨j,twinSelf _⟩
      exact ⟨i,twinFlip q⟩

def bed (n : Nat) := wrap (stair n)
def inBed (f : Nat → Crown) := ∀ n u, childOf u (f n) ↔ ∃ i, i < n ∧ f i = u

theorem bedOK : inBed bed := by
  intro n u
  obtain ⟨t,rfl⟩ := wrapEvery u
  unfold bed
  rw [wrappedEdge,stair]
  change (∃ j : Fin n, twin t (stair j.val)) ↔ _
  constructor
  · rintro ⟨j,q⟩
    exact ⟨_,j.isLt,(wrapped.mpr q).symm⟩
  rintro ⟨j,h,q⟩
  exact ⟨⟨j,h⟩,wrapped.mp q.symm⟩

theorem onlyBed (f : Nat → Crown) : inBed f ↔ bed = f := by
  constructor
  · intro a
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      apply crownExt
      intro u
      rw [bedOK n u,a n u]
      apply exists_congr
      intro i
      by_cases b : i < n
      · rw [ih i b]
      simp [b]
  rintro rfl
  exact bedOK

end
end Kinetic
