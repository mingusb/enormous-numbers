import ParityLogic
import CrescendoVictory

/-! Comparison only. Every uniform key is recovered by evaluating
it once in the path algebra. Uniformity forces the result at every
other algebra by the homomorphism from the path algebra. -/

namespace Parity
open Classical
noncomputable section

open Caucus (Dossier code bond path)

def realize (p : Key) : Dossier := p.val Dossier code bond

def collapse {A : Type 5} (a : Sign → A) (f : A → A → A) : Locks.Object → A
  | .literal n d => a (n,d)
  | .pair l r => f (collapse a f l) (collapse a f r)

def eval {A : Type 5} (a : Sign → A) (f : A → A → A) (z : Dossier) :=
  collapse a f (choose (Caucus.onto z))

theorem computation {A : Type 5} (a : Sign → A) (f : A → A → A) (x : Locks.Object) :
    eval a f (path x) = collapse a f x := by
  rw [eval,Caucus.oneToOne (choose_spec (Caucus.onto (path x)))]

theorem foldFirst (p : Key) (A : Type 5) (a : Sign → A) (f : A → A → A) :
    eval a f (realize p) = p.val A a f := by
  apply p.property Dossier A code a bond f (eval a f)
  · intro t
    exact computation a f (.literal t.1 t.2)
  intro u v
  obtain ⟨x,rfl⟩ := Caucus.onto u
  obtain ⟨y,rfl⟩ := Caucus.onto v
  rw [computation,computation]
  exact computation a f (.pair x y)

theorem unique {x y : Key} (e : realize x = realize y) : x = y := by
  apply Subtype.ext
  funext A a f
  rw [← foldFirst,← foldFirst y,e]

theorem allPaths (x : Dossier) : ∃ u, realize u = x := by
  obtain ⟨s,h⟩ := x
  induction h with
  | one a => exact ⟨symbol a,rfl⟩
  | two _ _ l r =>
    obtain ⟨u,a⟩ := l
    obtain ⟨v,b⟩ := r
    exact ⟨fuse u v,congr (congrArg bond a) b⟩

def repr (x : Dossier) := choose (allPaths x)

@[simp] theorem realized (x : Dossier) : realize (repr x) = x := choose_spec (allPaths _)
@[simp] theorem reflected (u : Key) : repr (realize u) = u := unique (realized _)
@[simp] theorem num (n) : repr (Caucus.mark n) = natKey n := unique (realized _)

theorem reflectPair (x y : Dossier) : repr (bond x y) = fuse (repr x) (repr y) := by
  apply unique
  rw [realized]
  exact (congr (congrArg bond (realized x)) (realized y)).symm

end
end Parity
