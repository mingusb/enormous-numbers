import CensusLists
import KineticVictory

/-! Characterize the old space of signals from its universal property.
The incidence panel does not import this comparison. -/
namespace Etching
open Classical Census
noncomputable section

variable {M : Type 2}

/-- A range indexed by some member of the middle universe.
The fixed domain of h makes this presentation a simple-type predicate. -/
def narrow (P : M → Prop) :=
  ∃ (I : Type 1) (h : Member → M), ∀ x, P x ↔ ∃ a, a.1 = I ∧ h a = x

theorem rangeCriterion (z : M) (P : M → Prop) :
    narrow P ↔ ∃ (I : Type 1) (f : I → M), ∀ x, P x ↔ ∃ i, f i = x := by
  constructor
  · rintro ⟨I,h,g⟩
    refine ⟨I,fun i => h ⟨I,i⟩,fun x => (g x).trans ?_⟩
    constructor
    · rintro ⟨⟨J,a⟩,e,q⟩
      change J = I at e
      subst J
      exact ⟨a,q⟩
    rintro ⟨i,rfl⟩
    exact ⟨⟨_,i⟩,rfl,rfl⟩
  rintro ⟨I,f,w⟩
  let h (a : Member) := if e : a.1 = I then f (e ▸ a.2) else z
  refine ⟨I,h,fun x => (w x).trans ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨I,i⟩,rfl,by simp [h]⟩
  rintro ⟨⟨J,a⟩,e,rfl⟩
  change J = I at e
  subst J
  exact ⟨a,by simp [h]⟩

theorem image {I : Type 1} (z : M) (f : I → M) : narrow (fun x => ∃ i, f i = x) :=
  (rangeCriterion z _).mpr ⟨I,f,fun _ => Iff.rfl⟩

def grades (d : Nat → M) (t : Type → M) (u : Element → M)
    (p : M → M → M) (b : (M → Prop) → M) :=
  ∃ c : M → Nat, (∀ n, c (d n) = 0) ∧ (∀ A, c (t A) = 1) ∧
    (∀ a, c (u a) = 2) ∧ (∀ x y, c (p x y) = 3) ∧
    (∀ P, narrow P → c (b P) = 4)

def separated (d : Nat → M) (t : Type → M) (u : Element → M)
    (p : M → M → M) (b : (M → Prop) → M) :=
  (∀ x y, d x = d y → x = y) ∧ (∀ x y, t x = t y → x = y) ∧
  (∀ x y, u x = u y → x = y) ∧ (∀ x y a c, p x y = p a c → x = a ∧ y = c) ∧
  (∀ P Q, narrow P → narrow Q → b P = b Q → P = Q) ∧
  (∀ P, ¬narrow P → b P = d 0)

def generated (d : Nat → M) (t : Type → M) (u : Element → M)
    (p : M → M → M) (b : (M → Prop) → M) :=
  ∀ R : M → Prop, (∀ x, R (d x)) → (∀ A, R (t A)) →
    (∀ a, R (u a)) → (∀ x y, R x → R y → R (p x y)) →
    (∀ P, narrow P → (∀ x, P x → R x) → R (b P)) → ∀ x, R x

structure Frame (M : Type 2) where
  dig : Nat → M
  tag : Type → M
  elt : Element → M
  join : M → M → M
  set : (M → Prop) → M

def Fits (s : Frame M) :=
  grades s.dig s.tag s.elt s.join s.set ∧ separated s.dig s.tag s.elt s.join s.set ∧
    generated s.dig s.tag s.elt s.join s.set

open Kinetic

def canonical : Frame Signal :=
  ⟨digit,tag,fun v => token _ v.2,pair,port⟩

def kind : Raw → Nat
  | .digit _ => 0
  | .label _ => 1
  | .token _ _ => 2
  | .joint _ _ => 3
  | .bank _ _ => 4

theorem readKind (x : Raw) : kind (rep (make x)) = kind x := by
  have a : matchRaw (rep (make x)) x := same.mp (showRep _)
  generalize rep (make x) = y at *
  cases y <;> cases x <;> first | rfl | simp only [matchRaw] at a

theorem canonicalGrades : grades digit tag (fun v => token _ v.2) pair port := by
  refine ⟨fun x => kind (rep x),fun _ => readKind _,fun _ => readKind _,
    fun _ => readKind _,fun _ _ => readKind _,?_⟩
  intro P w
  obtain ⟨I,f,r⟩ := (rangeCriterion (digit 0) P).mp w
  rw [portOn r]
  exact readKind _

theorem canonicalSeparation : separated digit tag (fun v => token _ v.2) pair port := by
  refine ⟨fun _ _ h => digitEq.mp h,fun _ _ h => tagEq.mp h,?_,
    fun _ _ _ _ h => pairEq.mp h,?_,?_⟩
  · rintro ⟨A,x⟩ ⟨B,y⟩ h
    have t : A = B ∧ HEq x y := same.mp h
    exact Sigma.ext t.1 t.2
  · intro P Q a c h
    obtain ⟨I,f,e⟩ := (rangeCriterion (digit 0) _).mp a
    obtain ⟨J,g,r⟩ := (rangeCriterion (digit 0) _).mp c
    funext x
    apply propext
    rw [← portHas e,← portHas r,h]
  intro P a
  exact dite_eq_right (mt (rangeCriterion (digit 0) P).mpr a)

theorem canonicalGenerated : generated digit tag (fun v => token _ v.2) pair port := by
  intro R d t u j b s
  rw [← showRep s]
  generalize rep s = x
  induction x with
  | digit n => exact d n
  | label A => exact t A
  | token A x => exact u ⟨A,x⟩
  | joint a c h g =>
    have r : pair (make a) (make c) = make (.joint a c) := by
      apply same.mpr
      exact And.intro (same.mp (showRep _)) (same.mp (showRep _))
    exact r ▸ j _ _ h g
  | bank I f ih =>
    let P (x : Signal) := ∃ i, make (f i) = x
    have w : port P = make (.bank I f) := by
      rw [portOn (f:=fun i => make (f i)) (P:=P) (fun _ => Iff.rfl)]
      apply same.mpr
      constructor
      · exact fun i => ⟨i,same.mp (showRep _)⟩
      exact fun i => ⟨i,same.mp (showRep _)⟩
    rw [← w]
    exact b P (image (digit 0) (fun i => make (f i))) (by rintro _ ⟨i,rfl⟩; exact ih i)

theorem canonicalFits : Fits canonical :=
  ⟨canonicalGrades,canonicalSeparation,canonicalGenerated⟩

end
end Etching
