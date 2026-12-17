import DistancesLayer

namespace Distances
open Classical
noncomputable section

open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

variable {s : Size.{u}}

theorem Shelf.images (d : Shelf s) {p} (b : p ∈ Rooks.tests s) : captured p := by
  have f := d.visible
  have g := d.named
  have z := d.display (f:=Sample.w) (by simp [specimens])
  have q := d.title (f:=Sample.β) (by simp [spaces])
  simp [Rooks.tests] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine edge f (d.title (f:=fun c => c.v.1) (by simp [spaces])) ?_
    intro x y _
    constructor
    · rintro ⟨v,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (element v)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,l,h⟩ => ⟨(d.get i).v,l,h⟩
  · refine graph g q (d.title (f:=fun c => c.α × c.β) (by simp [spaces])) ?_
    intro x y w
    constructor
    · rintro ⟨A,B,rfl,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A B)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).α,(d.get i).β,a,b,c⟩
  · refine graph f z (d.display (f:=fun c => bundle (c.v.2,c.w.2)) (by simp [specimens])) ?_
    intro x y w
    constructor
    · rintro ⟨v,a,rfl,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (plain v.1 a.1 v a)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).v,(d.get i).w,a,b,c⟩
  · refine graph g q (d.title (f:=fun c => c.α → c.β) (by simp [spaces])) ?_
    intro x y w
    constructor
    · rintro ⟨A,B,rfl,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A B)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).α,(d.get i).β,a,b,c⟩
  · refine graph (d.display (f:=fun c => bundle c.fn) (by simp [specimens])) f
      (d.display (f:=fun c => bundle (c.fn c.v.2)) (by simp [specimens])) ?_
    intro x y w
    constructor
    · rintro ⟨v,a,rfl,rfl,l,rfl,h⟩
      obtain ⟨i,t⟩ := d.covers ⟨v.1,a.1,v,a,l,[]⟩
      refine ⟨i,by rw [t],by rw [t],?_⟩
      rw [t]
      have ha : a = bundle (l v.2) := by rw [h]
      exact congrArg _ ha
    rintro ⟨i,c,d',e⟩
    exact ⟨(d.get i).v,bundle ((d.get i).fn (d.get i).v.2),d',e,(d.get i).fn,c,rfl⟩
  · refine edge g (d.title (f:=fun c => List c.α) (by simp [spaces])) ?_
    intro x y _
    constructor
    · rintro ⟨A,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A A)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b⟩ => ⟨(d.get i).α,a,b⟩
  · refine edge g (d.display (f:=fun c => bundle ([] : List c.α)) (by simp [specimens])) ?_
    intro x y _
    constructor
    · rintro ⟨A,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A A)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b⟩ => ⟨(d.get i).α,a,b⟩
  refine graph f (d.display (f:=fun c => bundle c.seq) (by simp [specimens]))
    (d.display (f:=fun c => bundle (c.v.2 :: c.seq)) (by simp [specimens])) ?_
  intro x y w
  constructor
  · rintro ⟨a,rfl,l,rfl,rfl⟩
    obtain ⟨i,t⟩ := d.covers ⟨a.1,a.1,a,a,id,l⟩
    exact ⟨i,by rw [t],by rw [t],by rw [t]⟩
  exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).v,a,(d.get i).seq,b,c⟩

end
end Distances
