import BinderyShelf

namespace Bindery
open Classical
noncomputable section

open Locks
universe u

def point.{i} : Sample.{i} := unitOf (ULift.up.{i} ())

variable {data : Val.{u} → Object} {kind : Type u → Object} {box : Val.{u} → Object}

def shelves (data : Val.{u} → Object) (kind : Type u → Object) (box : Val.{u} → Object) :=
  stock (readings (plant ∘ data) (plant ∘ kind) (plant ∘ box))

theorem general {A : Type u} {B : Type v} (x : A → Object) (y : A → Object)
    {l : List (B → Spin)} (h : stock (sheet l)) (e : B → A)
    (p : (fun i => plant (x (e i))) ∈ l) (q : (fun i => plant (y (e i))) ∈ l)
    (r : ∀ a, ∃ b, e b = a) (b : B) : visible (arc x y) 0 := by
  apply raw h p q b
  intro i j
  constructor
  · rintro ⟨a,rfl,rfl⟩
    obtain ⟨k,g⟩ := r a
    exact ⟨k,by rw [g],by rw [g]⟩
  rintro ⟨k,s,t⟩
  exact ⟨e k,injective s,injective t⟩

def unitRow (a : Sample.{u}) : Row.{u} := ⟨a,_,id,[]⟩

theorem rowProjection (x : Sample.{u}) : ∃ r : Row.{u}, r.1 = x := ⟨unitRow x,rfl⟩

theorem boxed (h : shelves data kind box) : visible (arc data box) 0 :=
  general data box (stock.left (stock.left h)) Sigma.fst
    firstColumn (nextColumn firstColumn) rowProjection (unitRow point)

theorem allReadings (h : shelves data kind box) : seen (rules data kind) := by
  unfold shelves readings at h
  have a := h.left.left
  have b := h.left.right
  have w := h.right
  have every (A : Type u) : ∃ z : Type u × Type u, z.1 = A := ⟨(A,A),rfl⟩
  let e : Type u × Type u := (point.1,point.1)
  unfold rules
  refine .cons (general _ _ a Sigma.fst firstColumn (nextColumn (nextColumn (firstColumn)))
    rowProjection (unitRow point)) ?_
  refine .cons (general _ _ a Sigma.fst firstColumn (nextColumn (nextColumn (nextColumn (firstColumn))))
    rowProjection (unitRow point)) ?_
  refine .cons (general _ _ b Prod.fst firstColumn (nextColumn (firstColumn)) every e) ?_
  refine .cons (general _ _ b Prod.fst firstColumn (nextColumn (nextColumn (firstColumn))) every e) ?_
  refine .cons (frames₂ b _ _ _ (nextColumn (nextColumn (nextColumn (firstColumn))))
    (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn))))) e) ?_
  refine .cons (frames₂ b _ _ _ (nextColumn (nextColumn (nextColumn (firstColumn))))
    (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))) e) ?_
  refine .cons (frames₂ w _ _ _ (nextColumn (nextColumn (firstColumn)))
    (nextColumn (nextColumn (nextColumn (firstColumn)))) (point,point)) ?_
  refine .cons (raw a (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))
    (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))) (unitRow point) ?_) ?_
  · intro x y
    constructor
    · rintro ⟨v,l,rfl,rfl⟩
      exact ⟨⟨v,_,id,l⟩,rfl,rfl⟩
    rintro ⟨⟨v,_,_,l⟩,p,q⟩
    exact ⟨v,l,injective p,injective q⟩
  refine .cons (raw a (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))))
    (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))))) (unitRow point) ?_) .nil
  intro x y
  constructor
  · rintro ⟨v,A,f,rfl,rfl⟩
    exact ⟨⟨v,A,f,[]⟩,rfl,rfl⟩
  rintro ⟨⟨v,A,f,_⟩,p,q⟩
  exact ⟨v,A,f,injective p,injective q⟩

end
end Bindery
