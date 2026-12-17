import ColorRadixScale

/-! An iterator calculus. Reduction may take place in either child,
including arguments the outer function will discard. -/
namespace TreeColors
noncomputable section
namespace Calculus

inductive Ty
  | nat
  | fn (a b : Ty)

inductive Code
  | zero | inc | K | S | iter
  | app (f x : Code)

open Ty Code
local infixr:30 " ⇒ₜ " => Ty.fn
local infixl:68 " ⬝ " => Code.app

inductive Typed : Code → Ty → Prop
  | z : Typed zero nat
  | s : Typed inc (nat ⇒ₜ nat)
  | k {a b} : Typed K (a ⇒ₜ b ⇒ₜ a)
  | sub {a b c} : Typed S ((a ⇒ₜ b ⇒ₜ c) ⇒ₜ (a ⇒ₜ b) ⇒ₜ a ⇒ₜ c)
  | it {a} : Typed iter (a ⇒ₜ (a ⇒ₜ a) ⇒ₜ nat ⇒ₜ a)
  | ap {f x a b} : Typed f (a ⇒ₜ b) → Typed x a → Typed (f ⬝ x) b

inductive Step : Code → Code → Prop
  | drop {a b} : Step a (K ⬝ a ⬝ b)
  | dist {a b c} : Step (a ⬝ c ⬝ (b ⬝ c)) (S ⬝ a ⬝ b ⬝ c)
  | stop {z f} : Step z (iter ⬝ z ⬝ f ⬝ zero)
  | more {z f x} : Step (f ⬝ (iter ⬝ z ⬝ f ⬝ x)) (iter ⬝ z ⬝ f ⬝ (inc ⬝ x))
  | left {a b c} : Step a b → Step (a ⬝ c) (b ⬝ c)
  | right {a b c} : Step a b → Step (c ⬝ a) (c ⬝ b)

def size : Code → Nat
  | .app a b => size a + size b + 1
  | _ => 1

def numeral : Nat → Code
  | 0 => zero
  | n+1 => inc ⬝ numeral n

def Forward (a b : Code) := Step b a

def Lasts (n k : Nat) :=
  ∃ f y, size f ≤ n ∧ Typed f (nat ⇒ₜ nat) ∧
    Rewrite.Path Forward k (f ⬝ numeral n) y

def run (n : Nat) := peak (Lasts n)

end Calculus

def sixteenthEntry := Calculus.run fifteenthEntry

namespace Calculus
open Ty Code
local infixr:30 " ⇒ₜ " => Ty.fn
local infixl:68 " ⬝ " => Code.app

inductive Down : Code → Code → Prop
  | step {a b} : Step a b → Down a b
  | peel {a} : Down a (inc ⬝ a)

def Red : Ty → Code → Prop
  | nat,t => Acc Down t
  | a ⇒ₜ b,t => ∀ x, Red a x → Red b (t ⬝ x)

def Neutral (t : Code) :=
  (∀ x, t ≠ inc ⬝ x) ∧ t ≠ inc ∧
  (∀ x, t ≠ K ⬝ x) ∧ (∀ x y, t ≠ S ⬝ x ⬝ y) ∧
  (∀ x y, t ≠ iter ⬝ x ⬝ y) ∧ t ≠ K ∧ t ≠ S ∧ t ≠ iter ∧
  (∀ x, t ≠ S ⬝ x) ∧ (∀ x, t ≠ iter ⬝ x)

variable {a b c : Ty} {t x y z : Code}

theorem closed (e : Step x y) (r : Red a y) : Red a x := by
  induction a generalizing x y with
  | nat => exact (show Acc Down y from r).inv (Down.step e)
  | fn a b _ ih => exact fun t s => ih (Step.left e) (r _ s)

theorem smaller (h : Acc Down x) : Acc Step x := by
  induction h with
  | intro x _ ih => exact .intro _ (fun _ e => ih _ (.step e))

theorem leftChild {x y} (h : Acc Step (x ⬝ y)) : Acc Step x := by
  generalize eq : x ⬝ y = t at h
  induction h generalizing x with
  | intro t _ ih =>
    subst t
    exact .intro _ (fun p e => ih _ (.left e) rfl)

theorem applied (h : Neutral t) (x) : Neutral (t ⬝ x) := by
  obtain ⟨_,p,_,_,_,q,r,s,u,v⟩ := h
  simp [Neutral,p,q,r,s,u,v]

theorem saturated (a : Ty) :
    (∀ t, Red a t → Acc Step t) ∧
    (∀ t, Neutral t → (∀ x, Step x t → Red a x) → Red a t) := by
  induction a with
  | nat =>
    refine ⟨fun _ h => smaller h,?_⟩
    intro t h f
    apply Acc.intro
    intro x p
    cases p with
    | step e => exact f _ e
    | peel => exact False.elim (h.1 _ rfl)
  | fn a b ia ib =>
    constructor
    · intro t r
      exact leftChild (ib.1 _ (r _ (ia.2 zero (by simp [Neutral]) (fun _ e => by cases e))))
    intro t h f u r
    have z := ia.1 u r
    induction z with
    | intro u _ ih =>
      apply ib.2 _ (applied h u)
      intro v p
      cases p with
      | drop => exact False.elim (h.2.2.1 _ rfl)
      | dist => exact False.elim (h.2.2.2.1 _ _ rfl)
      | stop | more => exact False.elim (h.2.2.2.2.1 _ _ rfl)
      | left e => exact f _ e _ r
      | right e => exact ih _ e (closed e r)

theorem sn (r : Red a t) : Acc Step t := (saturated a).1 _ r
theorem sat (h : Neutral t) (f : ∀ x, Step x t → Red a x) : Red a t :=
  (saturated a).2 _ h f

theorem successor (p : Acc Down t) : Acc Down (inc ⬝ t) := by
  induction p with
  | intro t u ih =>
    constructor
    intro x h
    cases h with
    | peel => exact .intro _ u
    | step e =>
      cases e with
      | left e => cases e
      | right e => exact ih _ (.step e)

theorem constant (rx : Red a x) (ry : Red b y) : Red a (K ⬝ x ⬝ y) := by
  induction sn rx generalizing y with
  | intro x _ ix =>
    induction sn ry with
    | intro y _ iy =>
      apply sat (by simp [Neutral])
      intro u p
      cases p with
      | drop => exact rx
      | left e =>
        cases e with
        | left e => cases e
        | right e => exact ix _ e (closed e rx) ry
      | right e => exact iy _ e (closed e ry)

theorem substitute (rx : Red (a ⇒ₜ b ⇒ₜ c) x) (ry : Red (a ⇒ₜ b) y)
    (rz : Red a z) : Red c (S ⬝ x ⬝ y ⬝ z) := by
  induction sn rx generalizing y z with
  | intro x _ ix =>
    induction sn ry generalizing z with
    | intro y _ iy =>
      induction sn rz with
      | intro z _ iz =>
        apply sat (by simp [Neutral])
        intro t p
        cases p with
        | dist => exact rx _ rz _ (ry _ rz)
        | left e =>
          cases e with
          | left e =>
            cases e with
            | left e => cases e
            | right e => exact ix _ e (closed e rx) ry rz
          | right e => exact iy _ e (closed e ry) rz
        | right e => exact iz _ e (closed e rz)

theorem looping (rx : Red a x) (ry : Red (a ⇒ₜ a) y)
    (rz : Acc Down z) : Red a (iter ⬝ x ⬝ y ⬝ z) := by
  induction sn rx generalizing y z with
  | intro x _ ix =>
    induction sn ry generalizing z with
    | intro y _ iy =>
      induction rz with
      | intro z prev iz =>
        apply sat (by simp [Neutral])
        intro t p
        cases p with
        | stop => exact rx
        | more => exact ry _ (iz _ .peel)
        | left e =>
          cases e with
          | left e =>
            cases e with
            | left e => cases e
            | right e => exact ix _ e (closed e rx) ry (.intro _ prev)
          | right e => exact iy _ e (closed e ry) (.intro _ prev)
        | right e => exact iz _ (.step e)

theorem reducible (p : Typed t a) : Red a t := by
  induction p with
  | z => exact sat (by simp [Neutral]) (fun _ e => by cases e)
  | s => exact fun _ h => successor h
  | k => exact fun _ u _ v => constant u v
  | sub => exact fun _ u _ v _ w => substitute u v w
  | it => exact fun _ u _ v _ w => looping u v w
  | ap _ _ i j => exact i _ j

theorem strong (p : Typed t a) : Acc Step t := sn (reducible p)

end Calculus

end
end TreeColors
