import CaucusDesk

namespace Caucus
open Classical
noncomputable section

open Tickets (Axis Lamp Cell masks)

variable {n : Nat} {f : Lamp}

theorem rejection {A : Type u} (l : List A) (F : A → Vote)
    (h : ∀ a ∈ l, ballot n (F a)) : ballot (n+1) (fun s => ∀ a ∈ l, ¬F a s) := by
  let w : Nat → Vote := fun i => if u : i < l.length then F l[i] else fun _ => True
  have e (i) (u : i < l.length) : w i = F l[i] := by simp [w,u]
  have z : ∀ i ∈ List.range l.length, ballot n (w i) := by
    intro i d
    rw [e i (List.mem_range.mp d)]
    exact h _ (List.getElem_mem _)
  apply (review _ _ z).same
  intro s
  constructor
  · intro a x b
    obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp b
    rw [← e i u]
    exact a i (List.mem_range.mpr u)
  intro a i d
  rw [e i (List.mem_range.mp d)]
  exact a _ (List.getElem_mem _)

theorem dark {l : List Lamp} (h : ∀ f ∈ l, represented n f) :
    represented (n+1) (Tickets.dark l) :=
  fun e a => rejection l (fun f s => f (shrink e s)) (fun f u => h f u e a)

theorem represented.openOne (h : represented n f) (i : Axis) :
    represented (n+2) (Tickets.along i f) := by
  intro e a
  apply ((h e a).against.unanimous [e i]).same
  intro s
  constructor
  · intro u c b
    let t : Profile := fun j => if j = e i then convert (c i) else s j
    have z : district [e i] s t := by
      intro j d
      simp [t,show j ≠ e i by simpa using d]
    have r : shrink e t = c := by
      funext j
      by_cases w : j = i
      · subst j; simp [shrink,t]
      have y : e j ≠ e i := fun q => w (a _ _ q)
      simpa [shrink,t,y] using (b j w).symm
    exact r ▸ u t z
  intro u t d
  apply u (shrink e t)
  intro j w
  have y : e j ≠ e i := fun q => w (a _ _ q)
  rw [shrink,shrink,← d _ (by simp [y])]

theorem masked {l b : List Lamp} (h : b ∈ masks l) : b ⊆ l := by
  induction l generalizing b with
  | nil =>
    have : b = [] := by simpa [masks] using h
    rw [this]
    exact List.Subset.refl _
  | cons a l ih =>
    rw [masks] at h
    rcases List.mem_append.mp h with u|u
    · exact fun _ w => List.mem_cons_of_mem _ (ih u w)
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp u
    intro x w
    rcases List.mem_cons.mp w with rfl|b
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih m b)

theorem simulation (h : Tickets.lit f n) : represented (2*n) f := by
  induction n generalizing f with
  | zero => exact original h
  | succ n ih =>
    rw [Nat.mul_succ]
    rw [Tickets.lit,Tickets.layers,Tickets.wire] at h
    rcases List.mem_append.mp h with u|u
    · rcases List.mem_append.mp u with a|a
      · exact fun e d => (ih a e d).retain.retain
      obtain ⟨l,b,rfl⟩ := List.mem_map.mp a
      exact fun e d => (dark (n:=2*n) (fun _ w => ih (masked b w)) e d).retain
    obtain ⟨i,_,a⟩ := List.mem_flatMap.mp u
    obtain ⟨g,w,rfl⟩ := List.mem_map.mp a
    exact (ih w).openOne i

end
end Caucus
