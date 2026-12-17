import KineticPrograms

namespace Kinetic
open Classical
noncomputable section

theorem Area.list {A : Type} [Code A] {n} (a : Area A n) :
    Area (List A) (n+1+128) := (a.localize (fun _ : Unit => digit 0)).list.close

instance : Code Bool where
  send b := digit b.toNat
  exact := by
    intro x y p
    have k := digitEq.mp p
    cases x <;> cases y <;> first | rfl | contradiction

theorem Area.bool : Area Bool 16 := by
  unfold Area field spread
  have a := Area.prop
  unfold Area field spread at a
  apply Trace.eq a
  intro _
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨p,rfl⟩
    change ∃ x : Bool, send x = flag p
    unfold flag
    split
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  rintro ⟨b,rfl⟩
  cases b
  · exact ⟨False,show flag False = _ by rw [flag,ite_eq_right (fun h => h)];rfl⟩
  exact ⟨True,show flag True = _ by rw [flag,ite_eq_left trivial];rfl⟩

theorem Built.b1 : Built true 1 := Trace.one _
theorem Built.b0 : Built false 0 := Trace.zero _
theorem Built.toNat : Built Bool.toNat 19 := by
  apply Built.grow
  · apply Routed.abs Area.bool
    exact (Routed.var _ Bool).trace
  decide

theorem Built.less : Built (fun x y : Nat => x < y) 4000 := Built.lt
theorem Built.upto : Built (fun x y : Nat => x ≤ y) 3000 := Built.le

theorem Built.max : Built (@Max.max Nat _) 9000 := by
  apply Built.grow
  · apply Built.transfer (a:=fun x y : Nat => if x ≤ y then y else x)
    · apply Routed.abs Area.nat
      apply Routed.abs Area.nat
      exact ((((Built.upto.here _).ap ((Routed.var _ Nat).wk Nat)).ap
        (Routed.var _ Nat)).ite (Routed.var _ Nat) ((Routed.var _ Nat).wk Nat))
    funext x y
    exact Nat.max_def.symm
  decide

theorem Built.boolOf : Built (fun p : Prop => decide p) 80 := by
  apply Built.grow
  · apply Routed.abs Area.prop
    exact ((Routed.var _ Prop).ite (Built.b1.here _) (Built.b0.here _)).eq
      (fun _ => by split <;> simp_all)
  decide

end
end Kinetic
