import KineticNat

namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field

theorem Built.add : Built (Nat.add) (2000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count x (fun _ t => Nat.succ t))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.var _
          Nat)).ap (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat
          ((Routed.var _ Nat).succ)))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih => rw [Kinetic.count,ih];rfl
  decide

theorem Built.mul : Built (Nat.mul) (4000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count 0 (fun _ t => Nat.add t x))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.nat 0 _)).ap
          (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat (((Built.add.here
          _).ap (Routed.var _ Nat)).ap (((Routed.var _ Nat).wk Nat).wk Nat))))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih => rw [Kinetic.count,ih];rfl
  decide

theorem Built.power : Built (fun x y : Nat => x^y) (6000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count 1 (fun _ t => Nat.mul t x))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.nat 1 _)).ap
          (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat (((Built.mul.here
          _).ap (Routed.var _ Nat)).ap (((Routed.var _ Nat).wk Nat).wk Nat))))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih => rw [Kinetic.count,Nat.pow_succ,ih];rfl
  decide

theorem Built.le : Built (Nat.le) (3000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x y : Nat => ∃ i, Nat.add x i = y)
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (Routed.any
          (α:=Nat) Area.nat ((((Built.add.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap (Routed.var _
          Nat)).is ((Routed.var _ Nat).wk Nat)))))
    · funext x y
      apply propext
      constructor
      · rintro ⟨i,rfl⟩;exact Nat.le_add_right ..
      intro h
      exact ⟨y-x,Nat.add_sub_of_le h⟩
  decide

theorem Built.lt : Built (Nat.lt) (4000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (((Built.le.here
        _).ap (((Routed.var _ Nat).wk Nat).succ)).ap (Routed.var _ Nat))))
  decide

theorem Built.sub : Built (Nat.sub) (4000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count x (fun _ t => Kinetic.count 0 (fun i _ => i) t))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.var _
          Nat)).ap (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat
          (((((Built.count Area.nat).here _).ap (Routed.nat 0 _)).ap (Routed.lam (α:=Nat) (β:=(Nat → Nat))
          Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat ((Routed.var _ Nat).wk Nat)))).ap (Routed.var _ Nat))))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih =>
        rw [Kinetic.count,ih]
        change Kinetic.count 0 (fun i _ => i) (x-y) = x-Nat.succ y
        rw [Nat.sub_succ]
        cases x-y <;> rfl
  decide

end
end Kinetic
