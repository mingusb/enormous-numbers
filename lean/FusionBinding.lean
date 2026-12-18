import FusionIngredients

namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

theorem put_back (x : A) : get A (put x) = x := Vessel.back _
theorem put_forth (x : Bin A) : put (get A x) = x := Vessel.forth _

theorem jar_inj {x y : A} (h : jar x = jar y) : x = y := by
  have a := congrArg (get A) (atom_inj h)
  simpa only [put_back] using a

theorem ifHere {X : Type 8} (x : X) (f : X → Dot) : ifPoint X (.point x) f = f x := by
  have h : ∃ a : X, Dot.point a = Dot.point x := ⟨x,rfl⟩
  rw [ifPoint,dite_eq_left h,atom_inj (choose_spec h)]

theorem ifBuilt {X Y : Type 8} (f : X → Y) {g : X → Dot}
    (a : ∀ x, g x = .point (f x)) : ifMap X Y g = .point f := by
  have h : ∃ f : X → Y, ∀ x, Dot.point (f x) = g x := ⟨f,fun x => (a x).symm⟩
  rw [ifMap,dite_eq_left h]
  exact congrArg (@Dot.point (X → Y)) (funext fun x => atom_inj ((choose_spec h x).trans (a x)))

theorem Domain.num : Domain Nat 1 := stocked in0_6
theorem Domain.logic : Domain Prop 1 := stocked in0_7
theorem Domain.bit : Domain Bool 1 := stocked in5_12
theorem Domain.nil : Domain Empty 1 := stocked in2_0
theorem Domain.unit : Domain Unit 1 := stocked in2_1

theorem Domain.fn (a : Domain A n) (b : Domain B m) : Domain (A → B) (max n m+1) :=
  fun u v => (a u v).join (b u v) in0_3
theorem Domain.prod (a : Domain A n) (b : Domain B m) : Domain (A × B) (max n m+1) :=
  fun u v => (a u v).join (b u v) in1_0
theorem Domain.sum (a : Domain A n) (b : Domain B m) : Domain (A ⊕ B) (max n m+1) :=
  fun u v => (a u v).join (b u v) in2_3
theorem Domain.list (a : Domain A n) : Domain (List A) (n+1) :=
  fun u v => (a u v).turn in1_4

theorem here (s : Lab I) (A : Type u) [Vessel A] : Hit (push s A) (fun x => x.2) 1 := by
  obtain ⟨f,h,_⟩ := labLeft (push s A)
  exact ⟨_,collides in0_0 h h,fun _ => rfl⟩

theorem Seen.under {v : I → Dot} (t : Seen s v n) (B : Type u) [Vessel B] :
    Seen (push s B) (fun i => v i.1) (n+1) := by
  obtain ⟨f,h,a⟩ := t
  have q := collides in0_1 h h
  rw [Nat.max_self] at q
  exact ⟨_,q,fun i => a i.1⟩

theorem Hit.under {v : I → A} (t : Hit s v n) (B : Type v) [Vessel B] :
    Hit (push s B) (fun i => v i.1) (n+1) := Seen.under t _

theorem application (f : A → B) (x : A) :
    evaluate (.pair (name B) (jar f)) (jar x) = jar (f x) := by
  change ifPoint (Bin A → Bin B) (.point (fun a => put (f (get A a))))
    (fun g => .point (g (put x))) = _
  rw [ifHere]
  dsimp only
  rw [put_back]
  rfl

theorem Hit.ap {f : I → A → B} {x : I → A}
    (p : Hit s f n) (q : Hit s x m) (b : Domain B k) :
    Hit s (fun i => f i (x i)) (max (max k n+1) m + 1) :=
  Seen.change (((b.use s).join p in0_2).join q in0_4) fun i => application (f i) (x i)

theorem Source.ap {f : A → B} {x : A}
    (p : Source f n) (q : Source x m) (b : Domain B k) :
    Source (f x) (max (max k n+1) m + 1) :=
  fun u v => (p u v).ap (q u v) b

theorem Domain.lam (a : Domain A k) (b : Domain B m)
    {f : I × A → B} (p : Hit (push s A) f n) :
    Hit s (fun i x => f (i,x)) (max (max k m + 1) n+1) := by
  obtain ⟨w,h,d⟩ := (a.use s).join (b.use s) in0_2
  obtain ⟨v,j,c⟩ := p
  refine ⟨_,collides in0_5 h j,?_⟩
  intro i
  rw [bind,d]
  change ifMap (Bin A) (Bin B) (fun x => v (.point x :: s.feed i)) =
    .point (fun x => put (f (i,get A x)))
  apply ifBuilt
  intro x
  have y := c (i,get A x)
  change v (.point (put (get A x)) :: s.feed i) = jar (f (i,get A x)) at y
  rw [put_forth] at y
  exact y

end
end Fusion
