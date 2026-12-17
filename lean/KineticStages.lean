import KineticRepeat

namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field
local instance ratCode : Code TreeColors.Rate := inferInstance
set_option exponentiation.threshold 600
theorem Built.prom : Built (TreeColors.promote) (5000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Nat)) (β:=(Nat → Nat)) (Area.nat.arr Area.nat) (Routed.lam (α:=Nat) (β:=Nat) Area.nat
        (((((Built.repeated Area.nat).here _).ap ((Routed.var _ (Nat → Nat)).wk Nat)).ap (((Built.add.here _).ap
        (Routed.var _ Nat)).ap (Routed.nat 2 _))).ap (Routed.var _ Nat))))
  decide

theorem Built.jump : Built (TreeColors.jump) (30000) := by
  apply Built.grow
  · exact (Routed.lam (α:=((Nat → Nat) → (Nat → Nat))) (β:=((Nat → Nat) → (Nat → Nat))) ((Area.nat.arr Area.nat).arr
        (Area.nat.arr Area.nat)) (Routed.lam (α:=(Nat → Nat)) (β:=(Nat → Nat)) (Area.nat.arr Area.nat) (Routed.lam
        (α:=Nat) (β:=Nat) Area.nat ((((((Built.repeated (Area.nat.arr Area.nat)).here _).ap (((Routed.var _ ((Nat →
        Nat) → (Nat → Nat))).wk (Nat → Nat)).wk Nat)).ap (((Routed.var _ (Nat → Nat)).wk Nat).ap (Routed.var _
        Nat))).ap ((Routed.var _ (Nat → Nat)).wk Nat)).ap ((((((Built.repeated (Area.nat.arr Area.nat)).here _).ap
        (((Routed.var _ ((Nat → Nat) → (Nat → Nat))).wk (Nat → Nat)).wk Nat)).ap (((Routed.var _ (Nat → Nat)).wk
        Nat).ap (Routed.var _ Nat))).ap ((Routed.var _ (Nat → Nat)).wk Nat)).ap (Routed.var _ Nat))))))
  decide

theorem Built.stage : Built (TreeColors.stage) (90000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=((Nat → Nat) → (Nat → Nat))) Area.nat (((((Built.repeated ((Area.nat.arr
        Area.nat).arr (Area.nat.arr Area.nat))).here _).ap (Built.jump.here _)).ap (Routed.var _ Nat)).ap
        (Built.prom.here _)))
  decide

theorem Built.diagonal : Built (TreeColors.diagonal) (100000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Nat)) (β:=(Nat → Nat)) (Area.nat.arr Area.nat) (Routed.lam (α:=Nat) (β:=Nat) Area.nat
        ((((Built.stage.here _).ap (((Routed.var _ (Nat → Nat)).wk Nat).ap (Routed.var _ Nat))).ap ((Routed.var _
        (Nat → Nat)).wk Nat)).ap (Routed.var _ Nat))))
  decide

theorem Built.stack : Built (TreeColors.stack) (8000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun k : Nat => Kinetic.count k (fun _ t => k^t))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.var _
          Nat)).ap (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat
          (((Built.power.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap (Routed.var _ Nat))))))
    · funext k i
      induction i with
      | zero => rfl
      | succ j ih => rw [Kinetic.count,TreeColors.stack,ih]
  decide

theorem Built.control : Built (TreeColors.controller) (20000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun (k : Nat) (T : TreeColors.Operator) => TreeColors.repeatOp T (TreeColors.stack k k))
    · exact (Routed.lam (α:=Nat) (β:=(((Nat → Nat) → (Nat → Nat)) → ((Nat → Nat) → (Nat → Nat)))) Area.nat
          (Routed.lam (α:=((Nat → Nat) → (Nat → Nat))) (β:=((Nat → Nat) → (Nat → Nat))) ((Area.nat.arr
          Area.nat).arr (Area.nat.arr Area.nat)) ((((Built.repeated (Area.nat.arr Area.nat)).here _).ap
          (Routed.var _ ((Nat → Nat) → (Nat → Nat)))).ap (((Built.stack.here _).ap ((Routed.var _ Nat).wk ((Nat →
          Nat) → (Nat → Nat)))).ap ((Routed.var _ Nat).wk ((Nat → Nat) → (Nat → Nat)))))))
    · funext k T
      exact (TreeColors.controllerCount k T).symm
  decide

theorem Built.amplify : Built (TreeColors.amplify) (130000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Nat)) (β:=(Nat → Nat)) (Area.nat.arr Area.nat) (Routed.lam (α:=Nat) (β:=Nat) Area.nat
        (((((Built.control.here _).ap (((Routed.var _ (Nat → Nat)).wk Nat).ap (Routed.var _ Nat))).ap
        (Built.diagonal.here _)).ap ((Routed.var _ (Nat → Nat)).wk Nat)).ap (Routed.var _ Nat))))
  decide

theorem Built.second : Built (TreeColors.secondEntry) (4200000) := by
  apply Built.grow
  · exact (((Built.diagonal.here _).ap (Built.mask.here _)).ap (((Built.power.here _).ap (Routed.nat 2 _)).ap
        (Routed.nat 512 _)))
  decide

theorem Built.third : Built (TreeColors.thirdEntry) (4400000) := by
  apply Built.grow
  · exact (((Built.amplify.here _).ap ((Built.diagonal.here _).ap (Built.mask.here _))).ap (((Built.power.here _).ap
        (Routed.nat 2 _)).ap (Routed.nat 512 _)))
  decide

theorem beyondThird : 2^TreeColors.thirdEntry < capacitor :=
  Nat.lt_of_lt_of_le (shortRun Built.third (by decide)) (charged (by decide))

end
end Kinetic
