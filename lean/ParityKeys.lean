import ParityMatrix

/-! A key acts on *every* binary algebra with marked constants.
Changing the carrier by a homomorphism must commute with evaluation. -/

namespace Parity
open Classical
noncomputable section

abbrev Data.{i} := (A : Type i) × A
abbrev Sign := Nat × Data.{4}
abbrev Action := (A : Type 5) → (Sign → A) → (A → A → A) → A

def uniform (x : Action) :=
  ∀ (A B : Type 5) (a : Sign → A) (b : Sign → B)
    (p : A → A → A) (q : B → B → B) (f : A → B),
    (∀ t, f (a t) = b t) → (∀ u v, f (p u v) = q (f u) (f v)) →
    f (x A a p) = x B b q

abbrev Key := {x // uniform x}

def symbol (t : Sign) : Key :=
  ⟨fun _ a _ => a t,fun _ _ _ _ _ _ _ e _ => e t⟩

def fuse (x y : Key) : Key :=
  ⟨fun A a p => p (x.val A a p) (y.val A a p),by
    intro A B a b p q f u v
    rw [v,x.property A B a b p q f u v,y.property A B a b p q f u v]⟩

abbrev box.{i} {A : Type i} (x : A) : Data.{i} := ⟨A,x⟩
def tag (k : Nat) (d : Data.{4}) : Key := symbol (k,d)

def t0 (v : Data.{0}) := tag 0 (box (ULift.up.{4} v))
def t1 (v : Data.{1}) := tag 1 (box (ULift.up.{4} v))
def t2 (v : Data.{2}) := tag 2 (box (ULift.up.{4} v))
def t3 (v : Data.{3}) := tag 3 (box (ULift.up.{4} v))
def t4 {A : Type 4} (x : A) := tag 4 (box x)
def natKey (i : Nat) := t0 (box i)

end
end Parity
