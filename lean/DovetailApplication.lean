import DovetailCompiler

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

variable {I : Type w} {s : I → Context} {A : Type u} {B : Type v}
  [Track.{u}] [Track.{v}] [Track.{max u v}] [Edge.{u,v}] {m n : Nat}
attribute [local irreducible] alphabet pools pages

theorem Has.call {f : I → A → B} {a : I → A}
    (h : Has.{max u v,_} s f n) (g : Has.{u,_} s a m)
    (p : Fits.{u} A) (q : Fits.{v} B) :
    Has.{v,_} s (fun i => f i (a i)) (n+m+1) := by
  obtain ⟨x,h,l⟩ := h
  obtain ⟨y,g,r⟩ := g
  have e := doubleOp.{u,v} p q (o:=Code.call.{u,v} A B) List.mem_cons_self
  let z := fun c : Context => read.{max u v} (A → B) (x c) fun b =>
    read.{u} A (y c) fun t => tag.{v} (b t)
  refine ⟨z,h.two g e (fun _ => rfl),fun i => ?_⟩
  dsimp only [z]
  rw [l,r,readTag.{max u v},readTag.{u}]

theorem Has.lam {f : I → A → B}
    (h : Has.{v,_} (extend s A) (fun i => f i.1 i.2) n)
    (p : Fits.{u} A) (q : Fits.{v} B) :
    Has.{max u v,_} s f (n+1) := by
  obtain ⟨x,h,a⟩ := h
  have e := doubleOp.{u,v} p q (o:=close.{u,v} A B)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  let z := fun c : Context =>
    if l : ∃ g : A → B, ∀ x', tag.{v} (g x') = x (tag.{u} x' :: c) then
      tag.{max u v} (choose l) else Cell.dead
  refine ⟨z,h.one e (fun _ => rfl),fun i => ?_⟩
  have l : ∃ g : A → B, ∀ x', tag.{v} (g x') = x (tag.{u} x' :: s i) :=
    ⟨f i,fun b => (a (i,b)).symm⟩
  have same : choose l = f i :=
    funext fun b => Track.inj.{v} ((choose_spec l b).trans (a (i,b)))
  dsimp only [z]
  rw [dite_eq_left l,same]

end
end Dovetail.Code
