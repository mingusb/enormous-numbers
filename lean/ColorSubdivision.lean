import ColorBoundary

namespace TreeColors
noncomputable section
namespace Octahedron

variable {A B : Type}

def subdivide (F : List A → B) : Nat → Test B → Test A
  | 0,p,_ => p []
  | n+1,p,l => boundary (subdivide F n (cone (F l) p)) l

theorem linear (F : List A → B) (n) (p q : Test B) (l) :
    subdivide F n (fun t => p t ^^ q t) l = (subdivide F n p l ^^ subdivide F n q l) := by
  induction n generalizing p q l with
  | zero => rfl
  | succ n ih =>
    have u (b) : subdivide F n (cone b (fun t => p t ^^ q t)) =
        (fun r => subdivide F n (cone b p) r ^^ subdivide F n (cone b q) r) :=
      funext (ih _ _)
    rw [subdivide,u,distribute,subdivide,subdivide]

theorem null (F : List A → B) (n) : subdivide F n (fun _ => false) = (fun _ => false) := by
  funext l
  have q := linear F n (fun _ => false) (fun _ => false) l
  simpa using q

theorem chainMap (F : List A → B) (n) (p : Test B) :
    subdivide F (n+1) (boundary p) = boundary (subdivide F n p) := by
  induction n generalizing p with
  | zero =>
    funext l
    rw [subdivide]
    have q : cone (F l) (boundary p) [] = p [] := by rw [cone,boundary,boundary];simp
    rw [show subdivide F 0 (cone (F l) (boundary p)) = subdivide F 0 p from funext fun _ => q]
  | succ n ih =>
    funext l
    have q : cone (F l) (boundary p) = (fun t => p t ^^ boundary (cone (F l) p) t) :=
      funext (fun _ => by rw [cone,boundary])
    have e : subdivide F (n+1) (cone (F l) (boundary p)) =
        (fun r => subdivide F (n+1) p r ^^ boundary (subdivide F n (cone (F l) p)) r) := by
      rw [q,← ih]
      exact funext (linear _ _ _ _)
    rw [subdivide,e,distribute,twice,Bool.xor_false]

theorem equivariant {F : List A → B} {g : A → A} {j : B → B}
    (h : ∀ a l, F ((a::l).map g) = j (F (a::l))) (n) (p : Test B) (l) :
    subdivide F n p (l.map g) = subdivide F n (fun r => p (r.map j)) l := by
  induction n generalizing l p with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      rw [subdivide,subdivide,h,transform]
      congr 1
      funext t
      rw [ih]
      rfl

inductive Flag (F : List A → B) : List A → List B → Prop
  | done {l} : Flag F l []
  | more {l t v} : l ≠ [] → t.Sublist l → Flag F t v → Flag F l (F l :: v)

theorem support {F : List A → B} {n p q l}
    (h : subdivide F n p l ≠ subdivide F n q l) :
    ∃ v, Flag F l v ∧ v.length = n ∧ p v ≠ q v := by
  induction n generalizing l p q with
  | zero => exact ⟨[],.done,rfl,h⟩
  | succ n ih =>
    have z : l ≠ [] := by intro e;subst l;exact h rfl
    rw [subdivide,subdivide] at h
    obtain ⟨t,w,c⟩ := face h
    obtain ⟨v,u,r,y⟩ := ih c
    exact ⟨_,.more z w u,by simp [r],y⟩

end Octahedron

end
end TreeColors
