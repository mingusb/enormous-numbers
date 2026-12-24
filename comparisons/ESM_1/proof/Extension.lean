import Sixteen

/-!
# Enormous Finite Numbers in Lean · Numbers 17–1024

Indices in the challenge are one-based. 'a' lists the numerical values.
'construction' lists the mathematical methods used to define them.
'novel new old' records the judgment that the new construction is
mathematically different from the old one. This is an input to the model.
Lean does not infer mathematical originality from the spelling of a program.
-/
namespace Enormous.Challenge
set_option autoImplicit false
variable {Method : Type}

/-- Originality is a judgment about methods. A review that treats an
    identical method as new is inadmissible. -/
structure Assessment (Method : Type) where
  novel : Method → Method → Prop
  irreflexive : ∀ old, ¬ novel old old

instance : CoeFun (Assessment Method) (fun _ => Method → Method → Prop) :=
  ⟨Assessment.novel⟩

/-- The two conditions for a new entry. -/
def Accept (a : Nat → Nat) (construction : Nat → Method)
    (novel : Assessment Method) (n : Nat) : Prop :=
  a (n-1) < a n ∧
    ∀ i, 1 ≤ i → i < n → novel (construction n) (construction i)

/-- An initial segment of the continuation, possibly empty. -/
def Through (a : Nat → Nat) (construction : Nat → Method)
    (novel : Assessment Method) (n : Nat) : Prop :=
  ∀ j, 17 ≤ j → j ≤ n → Accept a construction novel j

/-- The existing catalogue, indexed from one. -/
def Catalogue (a : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 16 → a i = Sixteen.A i

/-- The sequence under consideration starts with the fixed catalogue and
    includes the challenges through n. -/
def Series (a : Nat → Nat) (construction : Nat → Method)
    (novel : Assessment Method) (n : Nat) : Prop :=
  16 ≤ n ∧ n ≤ 1024 ∧ Catalogue a ∧ Through a construction novel n

end Enormous.Challenge

namespace Enormous.Challenge
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] Sixteen.A
variable {Method : Type} {a : Nat → Nat} {construction : Nat → Method}
  {novel : Assessment Method} {n i j : Nat}

theorem first (base : Catalogue a) :
    Accept a construction novel 17 ↔
      Sixteen.A 16 < a 17 ∧
      ∀ k, 1 ≤ k → k ≤ 16 → novel (construction 17) (construction k) := by
  have tip := base 16 (by decide) (by decide)
  unfold Accept
  rw [show 17-1 = 16 from rfl,tip]
  exact and_congr_right fun _ =>
    ⟨fun f k lo hi => f k lo (by omega),fun f k lo hi => f k lo (by omega)⟩

/-- Adding one entry requires precisely its two conditions. -/
theorem extend (start : 16 ≤ n) (prior : Through a construction novel n) :
    Through a construction novel (n+1) ↔ Accept a construction novel (n+1) := by
  constructor
  · exact fun h => h (n+1) (by omega) (Nat.le_refl _)
  · intro h k lo hi
    by_cases t : k = n+1
    · exact t.symm ▸ h
    exact prior k lo (by omega)

/-- Comparing to just the last value suffices for numerical order. -/
theorem increasing (base : Catalogue a) (ok : Through a construction novel n)
    (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ n) : a i < a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases t : j+1 ≤ 16
    · rw [base i lo (by omega),base (j+1) (by omega) t]
      exact Sixteen.strict (by omega) (by omega) (by omega)
    have e : a j < a (j+1) := (ok (j+1) (by omega) hi).1
    by_cases f : i = j
    · subst i; exact e
    exact Nat.lt_trans (ih (by omega) (by omega)) e

/-- The condition on methods ranges over the complete history, even when
    the old method occurs in the initial catalogue. -/
theorem fullHistory (ok : Through a construction novel n)
    (start : 17 ≤ j) (hi : j ≤ n) (lo : 1 ≤ i) (old : i < j) :
    novel (construction j) (construction i) :=
  (ok j start hi).2 i lo old

/-- A statement for every one of the 1008 positions, with both directions.
    It makes no existence or originality claim about any future construction. -/
theorem characterization (base : Catalogue a) :
    Through a construction novel 1024 ↔
    ∀ j, 17 ≤ j → j ≤ 1024 → ∀ i, 1 ≤ i → i < j →
      a i < a j ∧ novel (construction j) (construction i) := by
  constructor
  · exact fun h _ l u _ b e =>
      ⟨increasing base h b e u,fullHistory h l u b e⟩
  · intro h j l u
    exact ⟨(h j l u (j-1) (by omega) (by omega)).1,
           fun k b e => (h j l u k b e).2⟩

/-- Identical methods cannot pass, for any choice of assessment. -/
theorem noReuse (h : Accept a construction novel n)
    (lo : 1 ≤ i) (lt : i < n) : construction n ≠ construction i := by
  intro eq
  have old := h.2 i lo lt
  rw [eq] at old
  exact novel.irreflexive _ old

/-- Within the announced range the existing catalogue and any accepted
    continuation need exactly two new checks at the next position. -/
theorem next (old : Series a construction novel n) (space : n < 1024) :
    Series a construction novel (n+1) ↔
      a n < a (n+1) ∧
      ∀ i, 1 ≤ i → i ≤ n → novel (construction (n+1)) (construction i) := by
  have step := extend old.1 old.2.2.2
  have pos := old.1
  constructor
  · intro s
    have t := step.mp s.2.2.2
    exact ⟨t.1,fun i l h => t.2 i l (by omega)⟩
  · rintro ⟨big,orig⟩
    exact ⟨by omega,space,old.2.2.1,
       step.mpr ⟨big, fun i l h => orig i l (by omega)⟩⟩

end Enormous.Challenge

#print axioms Enormous.Challenge.first
#print axioms Enormous.Challenge.extend
#print axioms Enormous.Challenge.increasing
#print axioms Enormous.Challenge.fullHistory
#print axioms Enormous.Challenge.characterization
#print axioms Enormous.Challenge.noReuse
#print axioms Enormous.Challenge.next

