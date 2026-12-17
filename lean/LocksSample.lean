import LocksActions

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

open Distances (Sample Row)

abbrev Draft.{l} :=
  (Type l × Type l) × (Val.{l} × Val.{l}) × (Val.{l} × Val.{l})

def raw (s : Size.{u}) (r : Draft.{u}) :=
  Object.pair (.pair (kind s r.1.1) (kind s r.1.2))
    (.pair (.pair (data s r.2.1.1) (data s r.2.1.2))
           (.pair (data s r.2.2.1) (data s r.2.2.2)))

def ok (r : Draft.{u}) :=
  r.2.2.1.1 = (r.2.1.1.1 → r.2.1.2.1) ∧ r.2.2.2.1 = List r.2.1.1.1

def sketch (r : Sample.{u}) : Draft.{u} := ((r.α,r.β),(r.v,r.w),put r.fn,put r.seq)

def sheet (s : Size.{u}) (r : Sample.{u}) := raw s (sketch r)

theorem sketchOf {r : Draft.{u}} (u : ok r) : ∃ b, r = sketch b := by
  rcases r with ⟨⟨A,B⟩,⟨v,w⟩,⟨F,f⟩,L,l⟩
  change F = (v.1 → w.1) ∧ L = List v.1 at u
  obtain ⟨rfl,rfl⟩ := u
  exact ⟨⟨A,B,v,w,f,l⟩,rfl⟩

theorem Zone.wellShaped (h : Zone s) : answers (raw s) ok 16 := by
  have a := (computes.self (raw s)).right
  have l := h.kindOf a.left.left
  have r := h.kindOf a.left.right
  have u := h.kindOf a.right.left
  have v := h.kindOf a.right.right
  apply (((u.same (h.arrow l r)).and (v.same (h.sequence l))).raise (by decide)).change
  intro i
  exact and_congr ⟨fun e => h.tags e,congrArg (kind s)⟩
    ⟨fun e => h.tags e,congrArg (kind s)⟩

theorem Zone.sampled (h : Zone s) : domain (sheet s) 17 := by
  have q := h.objects.product h.objects
  have d : domain (raw s) 11 := (h.types.product h.types).product (q.product q)
  apply domain.where d h.wellShaped
  intro x
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨sketch r,rfl,rfl,rfl⟩
  rintro ⟨r,t,u⟩
  obtain ⟨b,rfl⟩ := sketchOf u
  exact ⟨b,t⟩

def row (r : Row) := Object.pair (natural r.index)
  (.pair (.pair (sheet Rooks.small r.a) (sheet Rooks.middle r.b))
    (.pair (sheet Rooks.large r.c) (sheet Rooks.upper r.d)))

theorem rowDomain : domain row 23 := by
  have q := natDomain.product ((zone0.sampled.product zone1.sampled).product
    (zone2.sampled.product zone3.sampled))
  apply q.equiv
  intro i
  constructor
  · rintro ⟨⟨n,⟨a,b⟩,c,d⟩,t⟩
    exact ⟨⟨n,a,b,c,d⟩,t⟩
  rintro ⟨r,t⟩
  exact ⟨(r.index,(r.a,r.b),r.c,r.d),t⟩

end
end Locks
