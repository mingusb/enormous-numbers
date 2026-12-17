import RooksView

namespace Rooks
open Classical
noncomputable section

universe u v

variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

variable {s : Size.{u}} {t : Size.{max u v}} {A B : I → Type u}
    {r : ∀ i, A i} {w : ∀ i, B i}

theorem item.pair (h : Sound s) (u : item e s r n) (v : item e s w m) :
    item e s (fun i => (r i,w i)) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show coupling s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,b,l,d,g⟩
    rw [← h.see l,← h.see d] at g
    exact g
  exact fun c => ⟨⟨_,r i⟩,⟨_,w i⟩,rfl,rfl,c⟩

theorem item.cons (h : Sound s) {l : ∀ i, List (A i)} (u : item e s r n) (v : item e s l m) :
    item e s (fun i => r i :: l i) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show insertAt s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,d,g⟩
    rw [← h.see d] at g
    obtain ⟨b,d,c⟩ := g
    rw [← h.one d] at c
    exact c
  exact fun c => ⟨⟨_,r i⟩,rfl,l i,rfl,c⟩

theorem item.apply (h : Sound s) {g : ∀ i, A i → B i}
    (u : item e s g n) (v : item e s r m) (b : label e s B k) :
    item e s (fun i => g i (r i)) (max (max n m) k+14) := by
  intro J f a d z l
  have c := label.isType h (calcAt.pull b d) l.read
  have q := calcAt.rel (h.ok (show evaluate s ∈ _ from by simp [tests]))
    (calcAt.pull u d) (calcAt.pull v d) l.read
  apply ((c.both q).showNow.later (by omega)).change
  intro j
  constructor
  · rintro ⟨⟨w,o⟩,v₁,v₂,t,y,p⟩
    rw [o] at y
    rw [← h.see t,← h.see y] at p
    obtain ⟨g',e',s'⟩ := p
    rw [← h.one e'] at s'
    exact o.trans (congrArg _ s'.symm)
  · intro l
    exact ⟨⟨_,l⟩,⟨_,r (a j)⟩,⟨_,g (a j) (r (a j))⟩,rfl,l,g (a j),rfl,rfl⟩

theorem label.up (h : Sound s) (a : liftOK.{u,v} s t)
    (d : label e s A n) : label e t (fun i => ULift.{v} (A i)) (n+12) := by
  apply calcAt.transform d (a (show carryType.{u,v} s t ∈ _ from by simp [lifts]))
  intro i z
  constructor
  · rintro ⟨j,c,m⟩
    rw [← h.mark c] at m
    exact m
  exact fun c => ⟨_,rfl,c⟩

theorem item.up (h : Sound s) (a : liftOK.{u,v} s t)
    (d : item e s r n) : item e t (fun i => ULift.up.{v} (r i)) (n+12) := by
  apply calcAt.transform d (a (show carryPoint.{u,v} s t ∈ _ from by simp [lifts]))
  intro i z
  constructor
  · rintro ⟨j,c,m⟩
    rw [← h.see c] at m
    exact m
  exact fun c => ⟨⟨_,r i⟩,rfl,c⟩

theorem item.down (h : Sound s) (b : Sound t) (a : liftOK.{u,v} s t)
    (d : item e t (fun i => ULift.up.{v} (r i)) n) (l : label e s A m) :
    item e s r (max n m+14) := by
  intro J f a' e' z w'
  have c := label.isType h (calcAt.pull l e') w'.read
  have q := calcAt.rel (a (show carryPoint.{u,v} s t ∈ _ from by simp [lifts]))
    w'.read (calcAt.pull d e') w'.read
  apply ((c.both q).showNow.later (by omega)).change
  intro j
  constructor
  · rintro ⟨⟨w,o⟩,v',t',y⟩
    rw [o] at t'
    rw [← h.see t'] at y
    have e : r (a' j) = w := congrArg ULift.down (b.one y)
    exact o.trans (congrArg _ e.symm)
  · intro l
    exact ⟨⟨_,l⟩,⟨_,r (a' j)⟩,l,rfl⟩

end
end Rooks
