import ColorRegisterSize

namespace TreeColors
noncomputable section
namespace Octahedron

abbrev Test (A : Type) := List A → Bool

variable {A B : Type}

def cone (a : A) (f : Test A) : Test A := fun l => f (a::l)
def boundary (f : Test A) : Test A
  | [] => false
  | a::l => f l ^^ boundary (cone a f) l

theorem zero (l : List A) : boundary (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [boundary,show cone a (fun _ => false) = (fun _ => false) by rfl,ih];rfl

theorem four (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem distribute (f g : Test A) (l) :
    boundary (fun t => f t ^^ g t) l = (boundary f l ^^ boundary g l) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [boundary,boundary,boundary,show cone a (fun t => f t ^^ g t) =
      (fun t => cone a f t ^^ cone a g t) by rfl,ih,four]

theorem twice (f : Test A) (l) : boundary (boundary f) l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [boundary,show cone a (boundary f) = (fun t => f t ^^ boundary (cone a f) t) by
      funext;rw [cone,boundary],distribute,ih]
    simp

theorem transform (f : Test B) (g : A → B) (l) :
    boundary f (l.map g) = boundary (fun t => f (t.map g)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,boundary,ih,boundary];rfl

theorem face {f g : Test A} {l} (h : boundary f l ≠ boundary g l) :
    ∃ t, t.Sublist l ∧ f t ≠ g t := by
  induction l generalizing f g with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    by_cases e : f l = g l
    · rw [boundary,boundary,e] at h
      obtain ⟨t,s,p⟩ := ih (f:=cone a f) (g:=cone a g) (fun q => h (by rw [q]))
      exact ⟨_,s.cons_cons a,p⟩
    exact ⟨_,(List.Sublist.refl _).cons a,e⟩

def symmetric (f : Test A) := ∀ {l t}, l.Perm t → f l = f t

theorem under (a : A) {f : Test A} (h : symmetric f) : symmetric (cone a f) :=
  fun e => h (List.Perm.cons a e)

theorem permute {f : Test A} (h : symmetric f) : symmetric (boundary f) := by
  intro l t e
  induction e generalizing f with
  | nil => rfl
  | cons a e ih => rw [boundary,boundary,h e,ih (under a h)]
  | swap a b l =>
    have q : cone a (cone b f) = cone b (cone a f) :=
      funext (fun t => h (List.Perm.swap _ _ _))
    rw [boundary,boundary,boundary,boundary,q]
    simp only [cone]
    generalize f (a::l) = s
    generalize f (b::l) = t
    cases s <;> cases t <;> simp
  | trans _ _ ih it => exact (ih h).trans (it h)

end Octahedron

end
end TreeColors
