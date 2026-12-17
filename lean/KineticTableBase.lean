import KineticPairs

namespace Kinetic
open Classical TreeColors.Table
noncomputable section
universe u
variable {ι : Sort u} {e : ι → Signal} {A B : ι → Type}
  [ca : ∀ i, Code (A i)] [cb : ∀ i, Code (B i)] {n : Nat}

theorem Live.takeL {f : ∀ i, A i × B i} (h : Live e f n) :
    Live e (fun i => (f i).1) (n+1) := h.wire.l.eq fun i => leftPair (send (f i).1) (send (f i).2)
theorem Live.takeR {f : ∀ i, A i × B i} (h : Live e f n) :
    Live e (fun i => (f i).2) (n+1) := h.wire.r.eq fun i => rightPair (send (f i).1) (send (f i).2)

def baseForm {D : Type} (b : Base D) := (b.z,b.S,b.add,b.mul)
instance {D : Type} [Code D] : Code (Base D) where
  send x := send (baseForm x)
  exact := by
    rintro ⟨z,s,a,m⟩ ⟨w,t,b,d⟩ eq
    have h := Code.exact eq
    simp only [baseForm,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem baseField (D : Type) [Code D] :
    field (Base D) =
      field (D × (D → D → Prop) × (D → D → D → Prop) × (D → D → D → Prop)) :=
  formField (f:=baseForm) (fun _ => rfl)
    (by rintro ⟨z,s,a,m⟩;exact ⟨⟨z,s,a,m⟩,rfl⟩)

theorem Zone.sim_Table_Base (h : Zone e A n) :
    Zone e (fun i => Base (A i)) (30*n+1200) := by
  let s := h.arr (h.arr (Area.prop.localize e))
  let a := h.arr s
  let t := h.prod (s.prod (a.prod a))
  exact (t.reframe (B:=fun i => Base (A i)) fun i => baseField (A i)).bump (by omega)

theorem Zone.tableForm (h : Zone e A n) :
    Live (line e (fun i => Base (A i))) (fun i => baseForm i.2) 1 := h.sim_Table_Base.here.wire

theorem Live.sim_Table_Base_z (h : Zone e A n) :
    Live e (fun i => @Base.z (A i)) (30*n+1210) :=
  (h.sim_Table_Base.lam h.tableForm.takeL).bump (by omega)

theorem Live.sim_Table_Base_S (h : Zone e A n) :
    Live e (fun i => @Base.S (A i)) (30*n+1210) :=
  (h.sim_Table_Base.lam h.tableForm.takeR.takeL).bump (by omega)

theorem Live.sim_Table_Base_add (h : Zone e A n) :
    Live e (fun i => @Base.add (A i)) (30*n+1210) :=
  (h.sim_Table_Base.lam h.tableForm.takeR.takeR.takeL).bump (by omega)

theorem Live.sim_Table_Base_mul (h : Zone e A n) :
    Live e (fun i => @Base.mul (A i)) (30*n+1210) :=
  (h.sim_Table_Base.lam h.tableForm.takeR.takeR.takeR).bump (by omega)

end
end Kinetic
