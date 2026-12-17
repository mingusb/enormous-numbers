import KineticFirst

namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field

theorem Built.repeated {α : Type} [Code α] {n} (ar : Area α n) : Built (@TreeColors.repeatOp α) (200*n + 2000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun (f : α → α) (i : Nat) (x : α) => Kinetic.count x (fun _ y => f y) i)
    · exact (Routed.lam (α:=(α → α)) (β:=(Nat → (α → α))) (ar.arr ar) (Routed.lam (α:=Nat) (β:=(α → α)) Area.nat
          (Routed.lam (α:=α) (β:=α) ar (((((Built.count ar).here _).ap (Routed.var _ α)).ap (Routed.lam (α:=Nat)
          (β:=(α → α)) Area.nat (Routed.lam (α:=α) (β:=α) ar ((((((Routed.var _ (α → α)).wk Nat).wk α).wk Nat).wk
          α).ap (Routed.var _ α))))).ap ((Routed.var _ Nat).wk α)))))
    · funext f i x
      induction i with
      | zero => rfl
      | succ i ih => rw [Kinetic.count,TreeColors.repeatOp,ih]
  omega

end
end Kinetic
