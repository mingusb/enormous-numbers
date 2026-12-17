import KineticDuel

namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field
local instance posCode : Code Position := inferInstance
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 500
theorem Built.inBed : Built (inBed) (20000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Crown)) (β:=Prop) (Area.nat.arr Area.crown) (Routed.every (α:=Nat) Area.nat
        (Routed.every (α:=Crown) Area.crown ((((Built.child.here _).ap (Routed.var _ Crown)).ap ((((Routed.var _ (Nat
        → Crown)).wk Nat).wk Crown).ap ((Routed.var _ Nat).wk Crown))).iff (Routed.any (α:=Nat) Area.nat
        ((((Built.lt.here _).ap (Routed.var _ Nat)).ap (((Routed.var _ Nat).wk Crown).wk Nat)).and ((((((Routed.var _
        (Nat → Crown)).wk Nat).wk Crown).wk Nat).ap (Routed.var _ Nat)).is ((Routed.var _ Crown).wk Nat))))))))
  decide

theorem Built.bed : Built bed 20008 := Built.solve (α:=Nat → Crown) Built.inBed onlyBed

theorem Built.enter : Built (enter) (6000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Crown) (β:=((Nat → Crown) → (Nat → Crown))) Area.crown (Routed.lam (α:=(Nat → Crown))
        (β:=(Nat → Crown)) (Area.nat.arr Area.crown) (Routed.lam (α:=Nat) (β:=Crown) Area.nat (((Routed.var _ Nat).is
        (Routed.nat 0 _)).ite (((Routed.var _ Crown).wk (Nat → Crown)).wk Nat) (((Routed.var _ (Nat → Crown)).wk
        Nat).ap (((Built.sub.here _).ap (Routed.var _ Nat)).ap (Routed.nat 1 _)))))))
  decide

theorem Built.agree : Built (agree) (26000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=((Nat → Crown) → ((Nat → Crown) → Prop))) Area.nat (Routed.lam (α:=(Nat → Crown))
        (β:=((Nat → Crown) → Prop)) (Area.nat.arr Area.crown) (Routed.lam (α:=(Nat → Crown)) (β:=Prop) (Area.nat.arr
        Area.crown) (Routed.every (α:=Nat) Area.nat ((((Built.lt.here _).ap (Routed.var _ Nat)).ap ((((Routed.var _
        Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Nat)).imp (Routed.every (α:=Nat) Area.nat ((((Built.lt.here _).ap
        (Routed.var _ Nat)).ap (((((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Nat).wk Nat)).imp
        ((((((((Routed.var _ (Nat → Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat)).is
        (((((Routed.var _ (Nat → Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat))).iff
        (((((Routed.var _ (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat)).is ((((Routed.var _ (Nat →
        Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat)))).and ((((Built.child.here _).ap (((((Routed.var _ (Nat →
        Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat))).ap (((((Routed.var _ (Nat →
        Crown)).wk (Nat → Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat))).iff (((Built.child.here _).ap
        ((((Routed.var _ (Nat → Crown)).wk Nat).wk Nat).ap ((Routed.var _ Nat).wk Nat))).ap ((((Routed.var _ (Nat →
        Crown)).wk Nat).wk Nat).ap (Routed.var _ Nat))))))))))))
  decide

theorem Built.roundC : Built (roundC) (110000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → ((Nat → Crown) → ((Nat → Crown) → Prop)))) (β:=(Nat → ((Nat → Crown) → ((Nat → Crown)
        → Prop)))) (Area.nat.arr ((Area.nat.arr Area.crown).arr ((Area.nat.arr Area.crown).arr Area.prop)))
        (Routed.lam (α:=Nat) (β:=((Nat → Crown) → ((Nat → Crown) → Prop))) Area.nat (Routed.lam (α:=(Nat → Crown))
        (β:=((Nat → Crown) → Prop)) (Area.nat.arr Area.crown) (Routed.lam (α:=(Nat → Crown)) (β:=Prop) (Area.nat.arr
        Area.crown) (((((Built.agree.here _).ap (((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat → Crown))).ap
        ((Routed.var _ (Nat → Crown)).wk (Nat → Crown))).ap (Routed.var _ (Nat → Crown))).and ((Routed.every
        (α:=Crown) Area.crown (Routed.any (α:=Crown) Area.crown (((((((((Routed.var _ (Nat → ((Nat → Crown) → ((Nat →
        Crown) → Prop)))).wk Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Crown).wk Crown).ap (((Built.add.here _).ap
        (((((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat → Crown)).wk Crown).wk Crown)).ap (Routed.nat 1 _))).ap
        (((Built.enter.here _).ap ((Routed.var _ Crown).wk Crown)).ap ((((Routed.var _ (Nat → Crown)).wk (Nat →
        Crown)).wk Crown).wk Crown))).ap (((Built.enter.here _).ap (Routed.var _ Crown)).ap (((Routed.var _ (Nat →
        Crown)).wk Crown).wk Crown))))).and (Routed.every (α:=Crown) Area.crown (Routed.any (α:=Crown) Area.crown
        (((((((((Routed.var _ (Nat → ((Nat → Crown) → ((Nat → Crown) → Prop)))).wk Nat).wk (Nat → Crown)).wk (Nat →
        Crown)).wk Crown).wk Crown).ap (((Built.add.here _).ap (((((Routed.var _ Nat).wk (Nat → Crown)).wk (Nat →
        Crown)).wk Crown).wk Crown)).ap (Routed.nat 1 _))).ap (((Built.enter.here _).ap (Routed.var _ Crown)).ap
        ((((Routed.var _ (Nat → Crown)).wk (Nat → Crown)).wk Crown).wk Crown))).ap (((Built.enter.here _).ap
        ((Routed.var _ Crown).wk Crown)).ap (((Routed.var _ (Nat → Crown)).wk Crown).wk Crown)))))))))))
  decide

theorem Built.duel : Built (duel) (1000000) := by
  apply Built.grow
  · exact ((((Built.count (Area.nat.arr ((Area.nat.arr Area.crown).arr ((Area.nat.arr Area.crown).arr
        Area.prop)))).here _).ap (Built.agree.here _)).ap (Routed.lam (α:=Nat) (β:=((Nat → ((Nat → Crown) → ((Nat →
        Crown) → Prop))) → (Nat → ((Nat → Crown) → ((Nat → Crown) → Prop))))) Area.nat (Routed.lam (α:=(Nat → ((Nat →
        Crown) → ((Nat → Crown) → Prop)))) (β:=(Nat → ((Nat → Crown) → ((Nat → Crown) → Prop)))) (Area.nat.arr
        ((Area.nat.arr Area.crown).arr ((Area.nat.arr Area.crown).arr Area.prop))) ((Built.roundC.here _).ap
        (Routed.var _ (Nat → ((Nat → Crown) → ((Nat → Crown) → Prop))))))))
  decide

theorem Built.tie : Built (tie) (1100000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=(Nat → (Nat → Prop))) Area.nat (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat
        (Routed.lam (α:=Nat) (β:=Prop) Area.nat (((((Built.duel.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap
        (Routed.nat 1 _)).ap (Routed.lam (α:=Nat) (β:=Crown) Area.nat ((Built.bed.here _).ap (((Routed.var _ Nat).wk
        Nat).wk Nat)))).ap (Routed.lam (α:=Nat) (β:=Crown) Area.nat ((Built.bed.here _).ap ((Routed.var _ Nat).wk
        Nat)))))))
  decide

end
end Kinetic
