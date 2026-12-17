import LocksAnswers

namespace Locks
open Classical
noncomputable section

universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

def domain {A : Type v} (f : A → Object) (n : Nat) :=
  answers id (fun x => ∃ a, x = f a) n

def attach {A : Type v} (e : I → Object) (f : A → Object) :=
  fun i : I × A => Object.pair (e i.1) (f i.2)

theorem computes.shift {A : Type v} (r : computes e x n) (f : A → Object) :
    computes (attach e f) (fun t => x t.1) (n+1) := by
  have a := r.pull (Prod.fst : I × A → I)
  exact ((pairLeft _ _).bind a).raise (by omega)

theorem answers.shift {A : Type v} (r : answers e p n) (f : A → Object) :
    answers (attach e f) (fun t => p t.1) (n+1) := by
  have a := r.pull (Prod.fst : I × A → I)
  exact ((pairLeft _ _).branch a).raise (by omega)

theorem current {A : Type v} (e : I → Object) (f : A → Object) :
    computes (attach e f) (fun t => f t.2) 0 := pairRight _ _

theorem domain.some {A : Type v} {f : A → Object} {P : I → A → Prop} (l : domain f n)
    (u : answers (attach e f) (fun i => P i.1 i.2) m) :
    answers e (fun i => ∃ x, P i x) (max n m+4) := by
  obtain ⟨r,v,w⟩ := (computes.branch (pairRight (fun x : Object × Object => x.1)
    (fun x => x.2)) (answers.pull l Prod.snd))
  obtain ⟨s,h,g⟩ := u
  refine ⟨_,(leftRule.rev.seq (v.inter h)).raise (by omega),?_⟩
  intro i j
  constructor
  · rintro ⟨t,⟨y,rfl⟩,a,b⟩
    obtain ⟨x,d⟩ := (w (e i,y) j).mp a
    change y = f x at d
    subst y
    exact ⟨x,(g (i,x) j).mp b⟩
  rintro ⟨x,d⟩
  exact ⟨_,⟨_,rfl⟩,(w (e i,f x) j).mpr ⟨x,rfl⟩,(g (i,x) j).mpr d⟩

theorem domain.every {A : Type v} {f : A → Object} {P : I → A → Prop} (l : domain f n)
    (u : answers (attach e f) (fun i => P i.1 i.2) m) :
    answers e (fun i => ∀ x, P i x) (max n m+6) :=
  (((domain.some (P:=fun i x => ¬ P i x) l u.not).not).raise (by omega)).change
    fun _ => by simp

theorem domain.where {A : Type v} {f : A → Object} (l : domain f n)
    {B : Type w} {g : B → Object} {good : A → Prop}
    (v : answers f good m) (u : ∀ x, (∃ y, x = g y) ↔ ∃ z, x = f z ∧ good z) :
    domain g (max n m + 1) := by
  obtain ⟨r,c,d⟩ := l
  obtain ⟨s,h,t⟩ := v
  refine ⟨_,c.inter h,fun i j => ?_⟩
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨y,e⟩ := (d i j).mp a
    subst i
    exact (u _).mpr ⟨y,rfl,(t y j).mp b⟩
  intro b
  obtain ⟨y,e,w⟩ := (u _).mp b
  subst i
  exact ⟨(d _ _).mpr ⟨_,rfl⟩,(t _ _).mpr w⟩

end
end Locks
