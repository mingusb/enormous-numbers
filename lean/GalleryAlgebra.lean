import GalleryRuns

/-! Binary relations on a surface. Boolean operations and reflection are
free. One layer of relational product introduces one intermediate image.
Only the initial masks are supplied. -/

namespace Galleries
open Classical
noncomputable section

universe u
abbrev Plot (X : Type u) := X → X → Prop
abbrev Art (X : Type u) := Plot X → Prop

variable {X : Type u}

def turn (p : Plot X) : Plot X := fun x y => p y x
def meet (p q : Plot X) : Plot X := fun x y => p x y ∧ q x y
def negative (p : Plot X) : Plot X := fun x y => ¬p x y
def join (p q : Plot X) : Plot X := fun x y => ∃ z, p x z ∧ q z y

inductive mask (A : Art X) : Art X where
  | full : mask A (fun _ _ => True)
  | base {p} : A p → mask A p
  | flip {p} : mask A p → mask A (turn p)
  | stack {p q} : mask A p → mask A q → mask A (meet p q)
  | invert {p} : mask A p → mask A (negative p)

def links (A : Art X) : Art X := fun r =>
  A r ∨ ∃ p q, A p ∧ A q ∧ r = join p q

def art (L : List (Plot X)) : Nat → Art X
  | 0 => mask (fun p => p ∈ L)
  | k+1 => mask (links (art L k))

def face (f : X → Prop) : Plot X := fun x _ => f x
def project (h : Nat → X) (p : Plot X) : Board := fun c => p (h c.1) (h c.2)

def possible (L : List (Plot X)) (h : Nat → X) (k n : Nat) :=
  ∃ r f, art L k r ∧ diagram (project h r) ∧ play (project h r) f n

def record (L : List (Plot X)) (h : Nat → X) (k : Nat) :=
  if a : ∃ n, possible L h k n ∧ ∀ m, possible L h k m → m ≤ n
  then choose a else 0

end
end Galleries
