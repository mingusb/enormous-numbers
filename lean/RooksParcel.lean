import RooksExtract

namespace Rooks
open Classical
noncomputable section

universe u v

variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

variable {s : Size.{u}} {t : Size.{max u v}} {A B : I → Type u}
    {r : ∀ i, A i} {w : ∀ i, B i}

theorem parcel {d : Size.{u+1}} (a : collect s d ∈ checks)
    (h : Sound s) {v : I → Parcel.{u}} (r : calcAt e (fun i => s.showAt (v i)) n) :
    item e d v (n+12) := by
  apply calcAt.transform r a
  intro i w
  constructor
  · rintro ⟨p,b,c⟩
    rw [← h.see b] at c
    exact c
  exact fun g => ⟨v i,rfl,g⟩

theorem unpack {d : Size.{u+1}} (a : collect s d ∈ checks)
    (h : Sound d) {v : I → Parcel.{u}} (r : item e d v n) :
    calcAt e (fun i => s.showAt (v i)) (n+12) := by
  apply calcAt.reverse r a
  intro i w
  constructor
  · rintro ⟨p,b,c⟩
    rw [← h.one c] at b
    exact b
  exact fun g => ⟨v i,g,rfl⟩

theorem topParcel {v : I → Parcel.{2}} (r : calcAt e (fun i => large.showAt (v i)) n) :
    item e upper v (n+12) := parcel (more2 (by simp [next])) inLarge r

theorem openTop {v : I → Parcel.{2}} (r : item e upper v n) :
    calcAt e (fun i => large.showAt (v i)) (n+12) :=
  unpack (more2 (by simp [next])) inUpper r

theorem topSpace {v : I → Parcel.{2}} (r : item e upper v n) :
    item e upper (fun i => (v i).1) (n+24) :=
  item.see inLarge (A:=fun i => (v i).1) (r:=fun i => (v i).2) (openTop r)

theorem readMap {f g l : I → Parcel.{2}}
    (u : item e upper f n) (v : item e upper g m) (w : item e upper l k) :
    query e (fun i => ∃ d : (g i).1 → (l i).1, f i = ⟨_,d⟩ ∧ d (g i).2 = (l i).2)
      (max n (max m k)+24) := by
  apply query.later
  · apply (calcAt.rel (inLarge.ok (show evaluate large ∈ _ from by simp [tests]))
      (openTop u) (openTop v) (openTop w)).change
    intro i
    constructor
    · rintro ⟨a,b,c,d,p⟩
      rw [← inLarge.see c,← inLarge.see d] at p
      obtain ⟨t,e,z⟩ := p
      exact ⟨t,inLarge.see e,z⟩
    rintro ⟨t,b,d⟩
    exact ⟨g i,l i,rfl,rfl,t,congrArg _ b,d⟩
  omega

theorem readList {g l r : I → Parcel.{2}}
    (u : item e upper g n) (v : item e upper l m) (w : item e upper r k) :
    query e (fun i => ∃ a : List (g i).1, l i = ⟨_,a⟩ ∧ r i = ⟨_,(g i).2 :: a⟩)
      (max n (max m k)+24) := by
  apply query.later
  · apply (calcAt.rel (inLarge.ok (show insertAt large ∈ _ from by simp [tests]))
      (openTop u) (openTop v) (openTop w)).change
    intro i
    constructor
    · rintro ⟨a,c,p⟩
      rw [← inLarge.see c] at p
      obtain ⟨t,e,z⟩ := p
      exact ⟨t,inLarge.see e,inLarge.see z⟩
    rintro ⟨t,b,d⟩
    exact ⟨g i,rfl,t,congrArg _ b,congrArg _ d⟩
  omega

end
end Rooks
