import BinderyLow

namespace Bindery
open Classical
noncomputable section

universe u
variable {n m : Nat} {p q : Energy} {i j : Site} {P Q : Setting → Prop}

def drawn (P : Setting → Prop) (n : Nat) :=
  ∃ p ∈ nest seed n, ∀ s, p s = 0 ↔ P s

theorem stage (h : p ∈ nest seed n) (u : n ≤ m) : p ∈ nest seed m := by
  induction u with
  | refl => exact h
  | step _ ih =>
    rw [nest,extend]
    exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem drawn.raise (h : drawn P n) (u : n ≤ m) : drawn P m := by
  obtain ⟨p,v,w⟩ := h
  exact ⟨_,stage v u,w⟩

theorem drawn.congr (h : drawn P n) (e : ∀ s, P s ↔ Q s) : drawn Q n := by
  obtain ⟨p,v,w⟩ := h
  exact ⟨_,v,fun s => (w s).trans (e s)⟩

theorem drawn.and (h : drawn P n) (k : drawn Q n) :
    drawn (fun s => P s ∧ Q s) (n+1) := by
  obtain ⟨p,v,w⟩ := h
  obtain ⟨q,t,u⟩ := k
  refine ⟨add p q,?_,fun s => by simp [add,w,u]⟩
  rw [nest,extend]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,v,List.mem_flatMap.mpr ⟨_,t,List.mem_cons_self⟩⟩)

theorem drawn.neg (h : drawn P n) : drawn (fun s => ¬ P s) (n+1) := by
  obtain ⟨p,v,w⟩ := h
  refine ⟨cut one p,?_,fun s => ?_⟩
  · rw [nest,extend]
    have a := stage (p:=one) (n:=0) (by exact List.mem_cons_self) (Nat.zero_le n)
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,a,List.mem_flatMap.mpr ⟨_,v,by simp⟩⟩)
  change 1 - p s = 0 ↔ ¬ P s
  rw [← w]
  omega

theorem site (i) : i ∈ sites := by cases i <;> simp [sites]

theorem drawn.choose (h : drawn P n) (i : Site) :
    drawn (fun s => ∃ x, P (drift i s x)) (n+1) := by
  obtain ⟨p,v,w⟩ := h
  refine ⟨relax i p,?_,fun s => by simp only [exactRelax,w]⟩
  rw [nest,extend]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,site i,List.mem_map.mpr ⟨_,v,rfl⟩⟩))

theorem read {A : Type u} {l : List (A → Spin)} (r : sheet l ⊆ seed)
    {f g} (v : f ∈ l) (w : g ∈ l) (z : A) (i j) :
    drawn (fun s => ∃ y, s i = f y ∧ s j = g y) 0 := by
  refine ⟨test f g i j,r ?_,fun s => exactTest z⟩
  exact List.mem_flatMap.mpr ⟨_,v,List.mem_flatMap.mpr ⟨_,w,
    List.mem_flatMap.mpr ⟨_,site i,List.mem_map.mpr ⟨_,site j,rfl⟩⟩⟩⟩

end
end Bindery
