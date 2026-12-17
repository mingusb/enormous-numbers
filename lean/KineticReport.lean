import KineticPlay

namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field

theorem Built.fresh : Built (TreeColors.fresh) (1200000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun d n => ∀ i, i < n → ¬ Kinetic.tie d i n)
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (Routed.every
          (α:=Nat) Area.nat ((((Built.lt.here _).ap (Routed.var _ Nat)).ap ((Routed.var _ Nat).wk Nat)).imp
          (((((Built.tie.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap (Routed.var _ Nat)).ap ((Routed.var _
          Nat).wk Nat)).neg)))))
    · funext d n
      exact propext (by simp only [TreeColors.fresh,tieOK,ne_eq])
  decide

theorem Built.prefixSum : Built (TreeColors.prefixSum) (2600000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun d => Kinetic.count 0 (fun i x => Nat.add x (if TreeColors.fresh d i then 2^i else 0)))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.nat 0 _)).ap
          (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat (((Built.add.here
          _).ap (Routed.var _ Nat)).ap ((((Built.fresh.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap
          ((Routed.var _ Nat).wk Nat)).ite (((Built.power.here _).ap (Routed.nat 2 _)).ap ((Routed.var _ Nat).wk
          Nat)) (Routed.nat 0 _)))))))
    · funext d k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Kinetic.count,TreeColors.prefixSum,ih]
        rfl
  decide

def report (d n : Nat) : Prop :=
  ∃ b, (∀ m, ∃ j, j < b ∧ tie d j m) ∧ TreeColors.prefixSum d b = n

theorem reportExact (d n) : report d n ↔ TreeColors.mask d = n := by
  simp only [report,tieOK]
  constructor
  · rintro ⟨b,h,rfl⟩
    exact TreeColors.independent (b:=b) h
  rintro rfl
  exact ⟨_,TreeColors.finalPrefix d,rfl⟩

theorem Built.report : Built (report) (4000000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (Routed.any (α:=Nat)
        Area.nat ((Routed.every (α:=Nat) Area.nat (Routed.any (α:=Nat) Area.nat ((((Built.lt.here _).ap (Routed.var _
        Nat)).ap (((Routed.var _ Nat).wk Nat).wk Nat)).and ((((Built.tie.here _).ap (((((Routed.var _ Nat).wk Nat).wk
        Nat).wk Nat).wk Nat)).ap (Routed.var _ Nat)).ap ((Routed.var _ Nat).wk Nat))))).and ((((Built.prefixSum.here
        _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap (Routed.var _ Nat)).is ((Routed.var _ Nat).wk Nat))))))
  decide

theorem Built.mask : Built TreeColors.mask 4000013 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    apply Routed.solve (P:=fun i => Kinetic.report i.2)
    · exact (Built.report.here _).ap (Routed.var _ Nat)
    exact fun _ => reportExact _
  decide

set_option exponentiation.threshold 600 in
theorem Built.first : Built TreeColors.entry 4010000 := by
  apply Built.grow
  · exact Built.mask.ap ((Built.power.ap (Routed.nat 2 _)).ap (Routed.nat 512 _))
  decide

end
end Kinetic
