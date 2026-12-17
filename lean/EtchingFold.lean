import EtchingModel

namespace Etching
open Classical Census Kinetic
noncomputable section
variable {M : Type 2}

def fold (s : Frame M) : Raw → M
  | .digit n => s.dig n
  | .label A => s.tag A
  | .token A x => s.elt ⟨A,x⟩
  | .joint x y => s.join (fold s x) (fold s y)
  | .bank I f => s.set (fun z => ∃ i : I, fold s (f i) = z)

variable {s : Frame M}

theorem kindRecovered (a : Fits s) : ∃ c : M → Nat, ∀ x, c (fold s x) = kind x := by
  obtain ⟨c,d,t,u,p,b⟩ := a.1
  refine ⟨c,?_⟩
  intro x
  cases x with
  | digit n => exact d n
  | label A => exact t A
  | token A x => exact u ⟨A,x⟩
  | joint x y => exact p _ _
  | bank _ f => exact b _ (image (s.dig 0) (fun i => fold s (f i)))

theorem foldEq (a : Fits s) (x y : Raw) : fold s x = fold s y ↔ matchRaw x y := by
  obtain ⟨c,w⟩ := kindRecovered a
  obtain ⟨d,t,u,p,b,_⟩ := a.2.1
  have tags {i j} (h : fold s i = fold s j) : kind i = kind j :=
    (w i).symm.trans ((congrArg c h).trans (w j))
  induction x generalizing y with
  | digit n =>
    cases y <;> simp only [matchRaw] <;> first
      | exact ⟨d _ _,fun e => by rw [e]⟩
      | exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | label A =>
    cases y <;> simp only [matchRaw] <;> first
      | exact ⟨t _ _,fun e => by rw [e]⟩
      | exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | token A x =>
    cases y with
    | token B y =>
      constructor
      · intro h
        exact Sigma.mk.inj (u ⟨A,x⟩ ⟨B,y⟩ h)
      intro h
      have e : A = B ∧ HEq x y := h
      exact congrArg s.elt (Sigma.ext e.1 e.2)
    | _ => exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | joint x z l r =>
    cases y with
    | joint j k =>
      constructor
      · intro h
        have g := p (fold s x) (fold s z) (fold s j) (fold s k) h
        exact And.intro ((l j).mp g.1) ((r k).mp g.2)
      intro h
      have e : matchRaw x j ∧ matchRaw z k := h
      rw [Etching.fold,Etching.fold,(l j).mpr e.1,(r k).mpr e.2]
    | _ => exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | bank I f h =>
    cases y with
    | bank J g =>
      have i := image (s.dig 0) (fun i => fold s (f i))
      have j := image (s.dig 0) (fun j => fold s (g j))
      rw [matchRaw,fold,fold]
      constructor
      · intro e
        have q := b _ _ i j e
        constructor
        · intro i
          have v : ∃ j, fold s (g j) = fold s (f i) :=
            (congrFun q (fold s (f i))) ▸ (show ∃ i', fold s (f i') = fold s (f i) from ⟨i,rfl⟩)
          obtain ⟨j,t⟩ := v
          exact ⟨j,(h i _).mp t.symm⟩
        intro j
        have v : ∃ i, fold s (f i) = fold s (g j) :=
          (congrFun q.symm (fold s (g j))) ▸ (show ∃ j', fold s (g j') = fold s (g j) from ⟨j,rfl⟩)
        obtain ⟨i,t⟩ := v
        exact ⟨i,(h i _).mp t⟩
      rintro ⟨q,r⟩
      apply congrArg s.set
      funext z
      apply propext
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,e⟩ := q i
        exact ⟨j,((h i _).mpr e).symm⟩
      rintro ⟨j,rfl⟩
      obtain ⟨i,e⟩ := r j
      exact ⟨i,(h i _).mpr e⟩
    | _ => exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩

theorem allFold (a : Fits s) (y : M) : ∃ x, fold s x = y := by
  apply a.2.2 (fun z => ∃ x, fold s x = z) (fun n => ⟨.digit n,rfl⟩)
    (fun A => ⟨.label A,rfl⟩) (fun t => ⟨.token _ t.2,rfl⟩) _ _ y
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨.joint i j,rfl⟩
  intro P h r
  obtain ⟨I,f,b⟩ := (rangeCriterion (s.dig 0) _).mp h
  have w (i : I) := r (f i) ((b _).mpr ⟨i,rfl⟩)
  refine ⟨.bank I (fun i => choose (w i)),?_⟩
  rw [fold]
  apply congrArg s.set
  funext z
  have h (i : I) : fold s (choose (w i)) = f i := choose_spec (w i)
  exact propext (by simp only [b,h])

def showIn (s : Frame M) (x : Signal) := fold s (rep x)

theorem display (a : Fits s) (x : Raw) : showIn s (make x) = fold s x :=
  (foldEq a _ _).mpr (same.mp (showRep _))

theorem bijective (a : Fits s) :
    (∀ x y, showIn s x = showIn s y ↔ x = y) ∧ (∀ z, ∃ x, showIn s x = z) := by
  constructor
  · intro x y
    exact (foldEq a _ _).trans (same.symm.trans (by rw [showRep,showRep]))
  intro z
  obtain ⟨x,rfl⟩ := allFold a z
  exact ⟨_,display a x⟩

end
end Etching
