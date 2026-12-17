import Init

/-! The signals for a population of interacting channels.  Scalar signals,
typed labels, ordered joints and banks of parallel wires can be nested.
A bank responds only to which signals are present, never their multiplicities. -/
namespace Kinetic
open Classical
noncomputable section

inductive Raw : Type 2
  | digit (n : Nat)
  | label (A : Type)
  | token (A : Type) (a : A)
  | joint (x y : Raw)
  | bank (I : Type 1) (w : I → Raw)

def matchRaw : Raw → Raw → Prop
  | .digit n, .digit m => n = m
  | .label A, .label B => A = B
  | .token A a, .token B b => A = B ∧ HEq a b
  | .joint a b, .joint x y => matchRaw a x ∧ matchRaw b y
  | .bank _ f, .bank _ g =>
      (∀ i, ∃ j, matchRaw (f i) (g j)) ∧ (∀ j, ∃ i, matchRaw (f i) (g j))
  | _, _ => False

theorem reflexive (x) : matchRaw x x := by
  induction x with
  | bank _ f ih => exact ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩
  | joint _ _ h k => exact ⟨h,k⟩
  | token A a => exact ⟨rfl,HEq.rfl⟩
  | _ => exact rfl

theorem flip {x y} (p : matchRaw x y) : matchRaw y x := by
  induction x generalizing y with
  | bank _ f ih =>
    cases y <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨fun j => by obtain ⟨i,h⟩ := p.2 j; exact ⟨i,ih i h⟩,
           fun i => by obtain ⟨j,h⟩ := p.1 i; exact ⟨j,ih i h⟩⟩
  | joint _ _ a b =>
    cases y <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨a p.1, b p.2⟩
  | token A x =>
    cases y <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨p.1.symm,p.2.symm⟩
  | _ => cases y <;> simp only [matchRaw] at * <;> first | contradiction | exact p.symm

theorem chain {x y z} (p : matchRaw x y) (q : matchRaw y z) : matchRaw x z := by
  induction x generalizing y z with
  | bank _ f ih =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> try contradiction
    constructor
    · intro i
      obtain ⟨j,a⟩ := p.1 i
      obtain ⟨k,b⟩ := q.1 j
      exact ⟨k,ih i a b⟩
    intro k
    obtain ⟨j,b⟩ := q.2 k
    obtain ⟨i,a⟩ := p.2 j
    exact ⟨i,ih i a b⟩
  | joint _ _ a b =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨a p.1 q.1,b p.2 q.2⟩
  | token A x =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨p.1.trans q.1,p.2.trans q.2⟩
  | _ =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> first | contradiction | exact p.trans q

def wires : Setoid Raw := ⟨matchRaw,reflexive,flip,chain⟩
def Signal := Quotient wires

def make (x : Raw) : Signal := Quotient.mk wires x
theorem haveRep (v : Signal) : ∃ a, make a = v :=
  Quotient.inductionOn v (fun a => ⟨a,rfl⟩)
def rep (v : Signal) := choose (haveRep v)
theorem showRep (v : Signal) : make (rep v) = v := choose_spec (haveRep v)
theorem same {a b} : make a = make b ↔ matchRaw a b :=
  ⟨fun h => @Quotient.exact _ wires _ _ h,fun h => @Quotient.sound _ wires _ _ h⟩

def digit (n : Nat) := make (.digit n)
def tag (A : Type) := make (.label A)
def token (A : Type) (a : A) := make (.token A a)
def pair (x y) := make (.joint (rep x) (rep y))

def bank {I : Type 1} (g : I → Signal) : Signal :=
  make (.bank I (fun i => rep (g i)))

theorem digitEq {a b} : digit a = digit b ↔ a = b :=
  same
theorem tagEq {a b} : tag a = tag b ↔ a = b :=
  same
theorem tokenEq {A} {a b : A} : token A a = token A b ↔ a = b :=
  ⟨fun h => eq_of_heq ((show A = A ∧ HEq a b from same.mp h).2), fun h => h ▸ rfl⟩

theorem pairEq {x y z w} : pair x y = pair z w ↔ x = z ∧ y = w := by
  unfold pair
  rw [same,matchRaw,← same,← same,showRep,showRep,showRep,showRep]

theorem bankEq {I J : Type 1} {f : I → Signal} {g : J → Signal} :
    bank f = bank g ↔ (∀ i, ∃ j, f i = g j) ∧ (∀ j, ∃ i, f i = g j) := by
  unfold bank
  rw [same,matchRaw]
  simp only [← same,showRep]

end
end Kinetic
