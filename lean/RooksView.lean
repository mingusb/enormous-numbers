import RooksMem

namespace Rooks
open Classical
noncomputable section

universe u v

variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

variable {s : Size.{u}} {t : Size.{max u v}} {A B : I → Type u}
    {r : ∀ i, A i} {w : ∀ i, B i}

abbrev label (e : Desk I) (s : Size.{u}) (A : I → Type u) (n : Nat) :=
  calcAt e (fun i => s.name (A i)) n

abbrev item (e : Desk I) (s : Size.{u}) {A : I → Type u} (x : ∀ i, A i) (n : Nat) :=
  calcAt e (fun i => s.dot (x i)) n

theorem item.test (h : Sound s) {b : ∀ i, A i} (u : item e s r n) (v : item e s b m) :
    query e (fun i => r i = b i) (max n m+4) :=
  (calcAt.eq u v).change fun _ => ⟨fun l => h.one l,congrArg _⟩

theorem item.see (h : Sound s) (u : item e s r n) : label e s A (n+12) := by
  apply calcAt.transform u (h.ok (show typed s ∈ _ from by simp [tests]))
  intro i v
  constructor
  · rintro ⟨a,b,c⟩
    rw [← h.see b] at c
    exact c
  exact fun c => ⟨⟨_,r i⟩,rfl,c⟩

theorem label.isType (h : Sound s) (u : label e s A n) (b : calcAt e x m) :
    query e (fun i => ∃ y : A i, x i = s.dot y) (max n m+12) := by
  apply query.later
  · apply (calcAt.rel (h.ok (show typed s ∈ _ from by simp [tests])) b u b).change
    intro i
    constructor
    · rintro ⟨⟨a,y⟩,c,d⟩
      have l : A i = a := h.mark d
      subst a
      exact ⟨y,c⟩
    rintro ⟨y,c⟩
    exact ⟨⟨_,y⟩,c,rfl⟩
  omega

theorem label.prod (h : Sound s) (u : label e s A n) (v : label e s B m) :
    label e s (fun i => A i × B i) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show product s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,b,l,r,g⟩
    rw [← h.mark l,← h.mark r] at g
    exact g
  exact fun c => ⟨_,_,rfl,rfl,c⟩

theorem label.map (h : Sound s) (u : label e s A n) (v : label e s B m) :
    label e s (fun i => A i → B i) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show mappings s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,b,l,r,g⟩
    rw [← h.mark l,← h.mark r] at g
    exact g
  exact fun c => ⟨_,_,rfl,rfl,c⟩

theorem label.list (h : Sound s) (u : label e s A n) :
    label e s (fun i => List (A i)) (n+12) := by
  apply calcAt.transform u (h.ok (show sequences s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,l,g⟩
    rw [← h.mark l] at g
    exact g
  exact fun c => ⟨_,rfl,c⟩

theorem label.empty (h : Sound s) (u : label e s A n) :
    item e s (fun i => ([] : List (A i))) (n+12) := by
  apply calcAt.transform u (h.ok (show nilAt s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,l,g⟩
    rw [← h.mark l] at g
    exact g
  exact fun c => ⟨_,rfl,c⟩

end
end Rooks
