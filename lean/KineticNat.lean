import KineticSolve

namespace Kinetic
noncomputable section
universe u
def count {α : Sort u} (a : α) (b : Nat → α → α) : Nat → α
  | 0 => a
  | k+1 => b k (count a b k)
theorem countSpec {α : Sort u} (a : α) (b : Nat → α → α) (g : Nat → α) :
    (g 0 = a ∧ ∀ k, g (k+1) = b k (g k)) ↔ count a b = g := by
  constructor
  · intro d
    funext k
    induction k with
    | zero => exact d.1.symm
    | succ k ih => rw [count,ih,d.2]
  rintro rfl
  exact ⟨rfl,fun _ => rfl⟩

theorem Built.count {α : Sort u} [Code α] [Sized α] [Sized (Nat → α)] [Sized (α → α)] [Sized (Nat → α → α)] {n} (a : Area α n) :
    Built (@Kinetic.count α) (100*n+1000) := by
  apply Built.grow
  · apply Routed.abs a
    apply Routed.abs (Area.nat.arr (a.arr a))
    apply Routed.solve (α:=Nat→α) (ι:=PSigma (fun _ : PSigma (fun _ : Unit => α) => Nat → α → α))
      (P:=fun i g => g 0 = i.1.2 ∧ ∀ k, g (k+1) = i.2 k (g k))
    · apply Routed.abs (Area.nat.arr a)
      apply Routed.and
      · exact ((Routed.var _ (Nat → α)).ap (Routed.nat 0 _)).is
          (((Routed.var _ α).wk (Nat → α → α)).wk (Nat → α))
      apply Routed.all Area.nat
      exact (((Routed.var _ (Nat → α)).wk Nat).ap (Routed.var _ Nat).succ).is
        (((((Routed.var _ (Nat → α → α)).wk (Nat → α)).wk Nat).ap (Routed.var _ Nat)).ap
          (((Routed.var _ (Nat → α)).wk Nat).ap (Routed.var _ Nat)))
    · exact fun _ => countSpec _ _
  omega

end
end Kinetic
