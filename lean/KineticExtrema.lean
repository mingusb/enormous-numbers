import KineticBounds

namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field


def minP (p : Nat → Prop) (n : Nat) := p n ∧ ∀ k, p k → n ≤ k
def ansP (p : Nat → Prop) (n : Nat) :=
  TreeColors.Peak p n ∨ (¬ ∃ i, TreeColors.Peak p i) ∧ n = 0
def ansM (p : Nat → Prop) (n : Nat) :=
  minP p n ∨ (¬ ∃ i, p i) ∧ n = 0

theorem ansPExact (p n) : ansP p n ↔ TreeColors.peak p = n := by
  unfold ansP TreeColors.peak
  split
  · rename_i h
    have k := choose_spec h
    exact ⟨fun a => let b := a.resolve_right (fun u => u.1 h)
                    Nat.le_antisymm (b.2 _ k.1) (k.2 _ b.1),fun e => Or.inl (e ▸ k)⟩
  rename_i h
  exact ⟨fun a => (a.resolve_left (fun b => h ⟨_,b⟩)).2.symm,fun e => Or.inr ⟨h,e.symm⟩⟩

theorem ansMExact (p n) : ansM p n ↔ TreeColors.minimum p = n := by
  unfold ansM
  by_cases h : ∃ i, p i
  · have k := TreeColors.minimumSpec h
    exact ⟨fun a => let b := a.resolve_right (fun u => u.1 h)
                    Nat.le_antisymm (k.2 _ b.1) (b.2 _ k.1),fun e => Or.inl (e ▸ k)⟩
  rw [TreeColors.minimum,dite_eq_right h]
  exact ⟨fun a => (a.resolve_left (fun b => h ⟨_,b.1⟩)).2.symm,fun e => Or.inr ⟨h,e.symm⟩⟩

theorem Built.peakP : Built (TreeColors.Peak) (4000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Routed.var _ (Nat → Prop)).wk Nat).ap (Routed.var _ Nat)).and (Routed.every (α:=Nat) Area.nat
        (((((Routed.var _ (Nat → Prop)).wk Nat).wk Nat).ap (Routed.var _ Nat)).imp (((Built.le.here _).ap (Routed.var
        _ Nat)).ap ((Routed.var _ Nat).wk Nat)))))))
  decide

theorem Built.minP : Built (minP) (4000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Routed.var _ (Nat → Prop)).wk Nat).ap (Routed.var _ Nat)).and (Routed.every (α:=Nat) Area.nat
        (((((Routed.var _ (Nat → Prop)).wk Nat).wk Nat).ap (Routed.var _ Nat)).imp (((Built.le.here _).ap
        ((Routed.var _ Nat).wk Nat)).ap (Routed.var _ Nat)))))))
  decide

theorem Built.peakAns : Built (ansP) (9000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Built.peakP.here _).ap ((Routed.var _ (Nat → Prop)).wk Nat)).ap (Routed.var _ Nat)).or
        (((Routed.any (α:=Nat) Area.nat (((Built.peakP.here _).ap (((Routed.var _ (Nat → Prop)).wk Nat).wk Nat)).ap
        (Routed.var _ Nat))).neg).and ((Routed.var _ Nat).is (Routed.nat 0 _))))))
  decide

theorem Built.minAns : Built (ansM) (5000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Built.minP.here _).ap ((Routed.var _ (Nat → Prop)).wk Nat)).ap (Routed.var _ Nat)).or
        (((Routed.any (α:=Nat) Area.nat ((((Routed.var _ (Nat → Prop)).wk Nat).wk Nat).ap (Routed.var _
        Nat))).neg).and ((Routed.var _ Nat).is (Routed.nat 0 _))))))
  decide

theorem Built.peak : Built TreeColors.peak 10000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.prop)
    apply Routed.solve (P:=fun i => ansP i.2)
    · exact (Built.peakAns.here _).ap (Routed.var _ _)
    exact fun _ => ansPExact _
  decide

theorem Built.mini : Built TreeColors.minimum 6000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.prop)
    apply Routed.solve (P:=fun i => ansM i.2)
    · exact (Built.minAns.here _).ap (Routed.var _ _)
    exact fun _ => ansMExact _
  decide

end
end Kinetic
