import DovetailInterpreter

namespace Dovetail

open Classical
noncomputable section

/-- A finitary table has many infinite extensions. They all perform
the same test. Extensional equality in the allocation language suffices
for quantification over the extensions and over the steps. -/
def certified (n r : Nat) : Prop :=
  n+1 ≤ r ∧ ∀ (q : Nat) (d : Next) (x y : Mask) (i : List Bool),
    ¬ (q+i.length ≤ n ∧ ¬ ∀ t, ¬ observedBy q d x y i t) ∨
      observedBy q d x y i (r - (q+i.length))

theorem observes {q d x y i} :
    (¬ ∀ t, ¬ observedBy q d x y i t) ↔ Stops ⟨table q d x y,i⟩ := by
  simp only [observedRun,Stops,not_forall,not_not]

theorem certifiedIff (n r) : certified n r ↔ finish (n+1) ≤ r := by
  rw [cutoff]
  constructor
  · rintro ⟨l,f⟩
    refine ⟨l,fun p h c s => ?_⟩
    obtain ⟨d,x,y,e⟩ := completeTable h
    have g := f p.code.length d x y p.input
    rw [observes,observedRun,e] at g
    exact g.resolve_left (not_not.mpr ⟨Nat.le_of_lt_succ c,s⟩)
  · rintro ⟨l,f⟩
    refine ⟨l,fun q d x y i => ?_⟩
    rw [observes,observedRun]
    apply Classical.or_iff_not_imp_left.mpr
    rw [not_not]
    rintro ⟨c,s⟩
    have g := f _ (tableValid q d x y i) (by
      simp only [Job.cost,tableSize]
      exact Nat.lt_succ_of_le c) s
    simp only [Job.cost,tableSize] at g
    exact g

def isFirst (n r : Nat) : Prop :=
  certified n r ∧ ∀ t, ¬ certified n t ∨ r ≤ t

theorem firstIff (n r) : isFirst n r ↔ r = finish (n+1) := by
  simp only [isFirst,certifiedIff]
  constructor
  · rintro ⟨a,h⟩
    exact Nat.le_antisymm ((h _).resolve_left (not_not.mpr (Nat.le_refl _))) a
  · rintro rfl
    exact ⟨Nat.le_refl _,fun _ => Classical.em _ |>.symm⟩

theorem pickTime (n : Nat) : Code.select (isFirst n) 0 = finish (n+1) := by
  have e : ∃ r, isFirst n r := ⟨_,(firstIff n _).mpr rfl⟩
  rw [Code.select,dite_eq_left e]
  exact (firstIff _ _).mp (choose_spec e)

end

end Dovetail
