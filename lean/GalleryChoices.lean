import GalleryAlgebra

/-! Finiteness without enumerating the points of the surface. A branch
in a decision tree may skip any remaining tests by using identical children. -/

namespace Galleries
open Classical
noncomputable section

universe u
variable {X : Type u}

def small {Y : Type u} (P : Y → Prop) := ∃ l : List Y, ∀ y, P y → y ∈ l

def agrees (l : List (Plot X)) (a b c d : X) :=
  ∀ r ∈ l, r a b ↔ r c d

def determined (l : List (Plot X)) (p : Plot X) :=
  ∀ a b c d, agrees l a b c d → (p a b ↔ p c d)

def select (p q r : Plot X) : Plot X := fun x y => if p x y then q x y else r x y

def choices : List (Plot X) → List (Plot X)
  | [] => [(fun _ _ => False),(fun _ _ => True)]
  | p::l => (choices l).flatMap fun q => (choices l).map (select p q)

def branch (l : List (Plot X)) (p r : Plot X) : Plot X :=
  fun a b => ∃ x y, agrees l a b x y ∧ p x y ∧ r x y

variable {l : List (Plot X)} {p : Plot X}

theorem branchTest (l : List (Plot X)) (p r : Plot X) : determined l (branch l p r) := by
  intro a b c d h
  constructor
  · rintro ⟨x,y,w,u,v⟩
    exact ⟨x,y,fun f t => (h f t).symm.trans (w f t),u,v⟩
  rintro ⟨x,y,w,u,v⟩
  exact ⟨x,y,fun f t => (h f t).trans (w f t),u,v⟩

theorem chooseTree (h : determined l p) : p ∈ choices l := by
  induction l generalizing p with
  | nil =>
    by_cases e : ∃ a b, p a b
    · obtain ⟨x,y,w⟩ := e
      have z : p = (fun _ _ => True) := by
        funext a b
        exact propext <| iff_true_intro ((h x y a b (by simp [agrees])).mp w)
      rw [z]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have z : p = (fun _ _ => False) := by
      funext a b
      exact propext <| iff_false_intro (fun w => e ⟨a,b,w⟩)
    rw [z]
    exact List.mem_cons_self
  | cons r l ih =>
    rw [choices]
    refine List.mem_flatMap.mpr ⟨_,ih (branchTest l r p),List.mem_map.mpr
      ⟨_,ih (branchTest l (negative r) p),?_⟩⟩
    funext a b
    apply propext
    rw [select]
    by_cases u : r a b
    · rw [ite_eq_left u]
      constructor
      · rintro ⟨x,y,w,v,g⟩
        apply (h a b x y ?_).mpr g
        intro f e
        rcases List.mem_cons.mp e with rfl|b
        · exact iff_of_true u v
        exact w _ b
      exact fun g => ⟨a,b,fun _ _ => Iff.rfl,u,g⟩
    rw [ite_eq_right u]
    constructor
    · rintro ⟨x,y,w,v,g⟩
      apply (h a b x y ?_).mpr g
      intro f e
      rcases List.mem_cons.mp e with rfl|b
      · exact iff_of_false u v
      exact w _ b
    exact fun g => ⟨a,b,fun _ _ => Iff.rfl,u,g⟩

end
end Galleries
