import TicketsCards

namespace Tickets
open Classical
noncomputable section

theorem filterMask (s : List Lamp) (p : Lamp → Prop) :
    s.filter (fun f => decide (p f)) ∈ masks s := by
  induction s with
  | nil => exact List.mem_cons_self
  | cons a s ih =>
    rw [masks,List.filter_cons]
    by_cases t : p a
    · simp only [t,decide_true,ite_true]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    simp only [t,decide_false,Bool.false_eq_true,ite_false]
    exact List.mem_append_left _ ih

theorem axis (i : Axis) : i ∈ axes := by cases i <;> simp [axes]

def lit (f : Lamp) (n : Nat) := f ∈ layers origins n

variable {n m : Nat} {f g : Lamp}

theorem lit.raise (u : lit f n) (e : n ≤ m) : lit f m := by
  unfold lit at *
  induction e with
  | refl => exact u
  | step _ t =>
    rw [layers,wire]
    exact List.mem_append_left _ (List.mem_append_left _ t)

theorem lit.congr (u : lit f n) (e : ∀ c, f c ↔ g c) : lit g n :=
  (show f = g from funext fun c => propext (e c)) ▸ u

theorem lit.off (u : lit f n) (i : Axis) : lit (along i f) (n+1) := by
  rw [lit,layers,wire]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,axis i,List.mem_map.mpr ⟨_,u,rfl⟩⟩)

theorem inhibit {A : Type u} {F : A → Lamp} (u : ∀ a, lit (F a) n) :
    lit (fun c => ∀ a, ¬ F a c) (n+1) := by
  let pick := fun f => ∃ a, F a = f
  have e := filterMask (layers origins n) pick
  have d : lit (dark ((layers origins n).filter (fun f => decide (pick f)))) (n+1) := by
    rw [lit,layers,wire]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,e,rfl⟩))
  apply d.congr
  intro c
  constructor
  · intro h a
    exact h _ (List.mem_filter.mpr ⟨u a,decide_eq_true ⟨a,rfl⟩⟩)
  intro h g w
  obtain ⟨a,rfl⟩ := of_decide_eq_true (List.mem_filter.mp w).2
  exact h a

theorem lit.neg (u : lit f n) : lit (fun c => ¬ f c) (n+1) :=
  (inhibit (A:=Unit) (F:=fun _ => f) (fun _ => u)).congr fun _ => ⟨fun h => h (),fun h _ => h⟩

theorem lit.and (u : lit f n) (v : lit g n) : lit (fun c => f c ∧ g c) (n+2) := by
  let F : Bool → Lamp := fun b s => ¬ (if b then f else g) s
  have e : ∀ a, lit (F a) (n+1) := by
    rintro (_|_)
    · exact v.neg
    exact u.neg
  apply (inhibit e).congr
  intro c
  constructor
  · intro h
    exact ⟨Classical.byContradiction (h true),Classical.byContradiction (h false)⟩
  rintro ⟨a,b⟩ (_|_)
  · exact fun z => z b
  exact fun z => z a

theorem any {A : Type u} {F : A → Lamp} (u : ∀ a, lit (F a) n) :
    lit (fun c => ∃ a, F a c) (n+2) :=
  (inhibit u).neg.congr fun _ => by simp

end
end Tickets
