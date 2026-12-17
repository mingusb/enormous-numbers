import ExchangeMatch

namespace Exchanges
open Classical
noncomputable section

attribute [local irreducible] rounds lenses checks
variable {s t x y z : Office} {n : Nat}

theorem atLens (e : hue n s = hue n t) {f} (h : f ∈ lenses) (i : Slot) :
    s.slot i = f s.tray ↔ t.slot i = f t.tray :=
  initial (f:=fun u => u.slot i = f u.tray) e (by
    unfold checks
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_left _
      (List.mem_map.mpr ⟨_,h,rfl⟩)⟩)

theorem agrees (e : hue n s = hue n t) (i j : Slot) :
    s.slot i = s.slot j ↔ t.slot i = t.slot j :=
  initial (f:=fun u => u.slot i = u.slot j) e (by
    unfold checks
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_cons_self⟩)⟩)

theorem attached (e : hue n s = hue n t) (i j k : Slot) :
    s.slot i = attach (s.slot j) (s.slot k) ↔ t.slot i = attach (t.slot j) (t.slot k) :=
  initial (f:=fun u => u.slot i = attach (u.slot j) (u.slot k)) e (by
    unfold checks
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)⟩)⟩)

def away (l : List Direction) (x y : Office) :=
  (∀ i, some i ∉ l → x.slot i = y.slot i) ∧ (none ∉ l → x.tray = y.tray)

def change (d : Direction) (x y : Office) : Office :=
  ⟨fun i => if some i = d then y.slot i else x.slot i, if none = d then y.tray else x.tray⟩

theorem changeOne (d x y) : move d x (change d x y) :=
  ⟨fun i h => by simp [change,h],fun h => by simp [change,h]⟩

theorem uncons {l d} (a : away (d::l) x y) : away l (change d x y) y := by
  constructor
  · intro i h
    by_cases b : some i = d
    · simp [change,b]
    simpa [change,b] using a.1 i (by simp only [List.mem_cons,not_or];exact ⟨b,h⟩)
  intro h
  by_cases b : (none : Direction) = d
  · simp [change,b]
  simpa [change,b] using a.2 (by simp only [List.mem_cons,not_or];exact ⟨b,h⟩)

theorem follow (l : List Direction) (e : hue (n+l.length) x = hue (n+l.length) y)
    (a : away l x z) : ∃ w, away l y w ∧ hue n z = hue n w := by
  induction l generalizing x y with
  | nil =>
    have b := funext fun i => a.1 i (by simp)
    have g : x = z := by
      have c := a.2 (by simp)
      cases x;cases z;simp_all
    subst z
    exact ⟨y,⟨fun _ _=>rfl,fun _=>rfl⟩,e⟩
  | cons d l ih =>
    obtain ⟨t,u,v⟩ := step (n:=n+l.length) e (changeOne d x z)
    obtain ⟨w,b,q⟩ := ih v (uncons a)
    refine ⟨w,⟨?_,?_⟩,q⟩
    · intro i h
      simp only [List.mem_cons,not_or] at h
      exact (u.1 _ h.1).trans (b.1 _ h.2)
    intro h
    simp only [List.mem_cons,not_or] at h
    exact (u.2 h.1).trans (b.2 h.2)

end
end Exchanges
