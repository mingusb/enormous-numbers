import LocksTranslation

namespace Locks
open Classical
noncomputable section

open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

variable {s : Size.{u}} {t : Size.{max u v}}

abbrev data (s : Size.{u}) (x : Val.{u}) := key (s.showAt x)
abbrev kind (s : Size.{u}) (A : Type u) := key (s.name A)

variable {a b : I → Val.{v}} {c : Size.{v}} {A B : I → Type v}

theorem Zone.kindOf (h : Zone c) (q : computes e (fun i => data c (a i)) n) :
    computes e (fun i => kind c (a i).1) (n+1) :=
  applyArc h.points (l:=fun x => kind c x.1) (h.ops (by simp [rules,kind])) q

theorem Zone.sequence (h : Zone c) (q : computes e (fun i => kind c (A i)) n) :
    computes e (fun i => kind c (List (A i))) (n+1) :=
  applyArc h.tags (l:=fun x => kind c (List x)) (h.ops (by simp [rules,kind])) q

theorem Zone.nil (h : Zone c) (q : computes e (fun i => kind c (A i)) n) :
    computes e (fun i => data c (put ([] : List (A i)))) (n+1) :=
  applyArc h.tags (l:=fun x => data c (put ([] : List x))) (h.ops (by simp [rules,data])) q

theorem Zone.products (h : Zone c) (q : computes e (fun i => kind c (A i)) n)
    (r : computes e (fun i => kind c (B i)) m) :
    computes e (fun i => kind c (A i × B i)) (max n m+4) :=
  applyBoth h.tags h.tags (l:=fun x y => kind c (x × y)) (h.ops (by simp [rules,kind])) q r

theorem Zone.arrow (h : Zone c) (q : computes e (fun i => kind c (A i)) n)
    (r : computes e (fun i => kind c (B i)) m) :
    computes e (fun i => kind c (A i → B i)) (max n m+4) :=
  applyBoth h.tags h.tags (l:=fun x y => kind c (x → y)) (h.ops (by simp [rules,kind])) q r

theorem Zone.pair (h : Zone c) (q : computes e (fun i => data c (a i)) n)
    (r : computes e (fun i => data c (b i)) m) :
    computes e (fun i => data c (put ((a i).2,(b i).2))) (max n m+4) :=
  applyBoth h.points h.points (l:=fun x y => data c (put (x.2,y.2)))
    (h.ops (by simp [rules,data])) q r

theorem Zone.cons (h : Zone c) {l : ∀ i, List (a i).1}
    (q : computes e (fun i => data c (a i)) n)
    (r : computes e (fun i => data c (put (l i))) m) :
    computes e (fun i => data c (put ((a i).2::l i))) (max n m+4) := by
  apply computes.raise
  · apply computes.step (q.join r) h.insert
    intro i z
    constructor
    · rintro ⟨v,b,d,u⟩
      have g := h.points (Object.pair.inj d).1
      subst v
      have t := valEq (h.points (Object.pair.inj d).2)
      subst b
      exact u
    exact fun d => ⟨a i,l i,rfl,d⟩
  omega

theorem Zone.run (h : Zone c) {f : ∀ i, (a i).1 → (b i).1}
    (q : computes e (fun i => data c (a i)) n) (w : computes e (fun i => data c (b i)) m)
    (r : computes e (fun i => data c (put (f i))) k) :
    computes e (fun i => data c (put (f i (a i).2))) (max n (max m k) + 8) := by
  apply computes.raise
  · apply computes.step (r.join (q.join (h.kindOf w))) h.call
    intro i z
    constructor
    · rintro ⟨v,A,g,d,u⟩
      obtain ⟨v',w'⟩ := Object.pair.inj (Object.pair.inj d).2
      have t := h.points v'
      have s := h.tags w'
      subst v A
      have y := valEq (h.points (Object.pair.inj d).1)
      subst g
      exact u
    exact fun d => ⟨a i,(b i).1,f i,rfl,d⟩
  omega

end
end Locks
