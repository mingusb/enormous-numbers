import ColorHydraScale

/-! In a deterministic reduction system, reversing rules cannot
shorten a path to a normal form. -/
namespace TreeColors
open Classical
noncomputable section

def minimum (P : Nat → Prop) : Nat :=
  if h : ∃ i, P i then choose (naturalsLeast P h) else 0

theorem minimumSpec {P : Nat → Prop} (h : ∃ i, P i) :
    P (minimum P) ∧ ∀ j, P j → minimum P ≤ j := by
  unfold minimum
  rw [dite_eq_left h]
  exact choose_spec (naturalsLeast P h)

namespace Rewrite

inductive Path {A : Type} (R : A → A → Prop) : Nat → A → A → Prop
  | stay {a} : Path R 0 a a
  | via {k a b c} : R a b → Path R k b c → Path R (k+1) a c

def Both {A : Type} (R : A → A → Prop) (a b : A) := R a b ∨ R b a

def distance {A : Type} (R : A → A → Prop) (a b : A) :=
  minimum (fun k => Path (Both R) k a b)

def Deterministic {A : Type} (R : A → A → Prop) :=
  ∀ {a b c}, R a b → R a c → b = c

def Terminal {A : Type} (R : A → A → Prop) (z : A) := ∀ x, ¬R z x

section
variable {A : Type} {R : A → A → Prop} {a b z : A} {j k : Nat}

theorem chain (p : Path R j a b) (q : Path R k b z) : Path R (j+k) a z := by
  induction p with
  | stay => rw [Nat.zero_add]; exact q
  | via e _ ih => rw [Nat.succ_add]; exact .via e (ih q)

theorem convert (p : Path R k a b) : Path (Both R) k a b := by
  induction p with
  | stay => exact .stay
  | via e _ ih => exact .via (.inl e) ih

theorem noShortcut (d : Deterministic R) (s : Terminal R z)
    (f : Path R j a z) (p : Path (Both R) k a z) : j ≤ k := by
  induction p generalizing j with
  | stay =>
    cases f with
    | stay => exact Nat.le_refl _
    | via e => exact False.elim (s _ e)
  | via e _ ih =>
    rcases e with h|h
    · cases f with
      | stay => exact Nat.zero_le _
      | via g q =>
        obtain rfl := d h g
        exact Nat.succ_le_succ (ih s q)
    have t := ih s (.via h f)
    omega

theorem exactDistance (d : Deterministic R) (s : Terminal R z)
    (f : Path R k a z) : distance R a z = k := by
  obtain ⟨l,r⟩ := minimumSpec (P:=fun j => Path (Both R) j a z) ⟨k,convert f⟩
  exact Nat.le_antisymm (r k (convert f)) (noShortcut (R:=R) d s f l)

end

/-- Five constructors for states. All data are zero, successor,
empty lists and cons. There are no state-valued arguments. -/
inductive State where
  | start (x r : Nat)
  | run (a b : Nat) (ks : List Nat) (r : Nat)
  | mult (a b c : Nat) (ks : List Nat) (r : Nat)
  | plus (a b c d : Nat) (ks : List Nat) (r : Nat)
  | drain (b : Nat)

open State

/-- Eleven oriented equation schemes, interpreted in both directions
by distance. The parameter r is the number of pending rounds. -/
inductive Rule : State → State → Prop
  | finish {x} : Rule (start x 0) (drain x)
  | launch {k r} : Rule (start (k+2) (r+1)) (run (k+2) (k+2) [k] r)
  | result {a b r} : Rule (run a b [] r) (start b r)
  | base {a b s r} : Rule (run a b (0::s) r) (mult a b 0 s r)
  | one {a k s r} : Rule (run a 0 ((k+1)::s) r) (run a 1 s r)
  | expand {a b k s r} :
      Rule (run a (b+1) ((k+1)::s) r) (run a b ((k+1)::k::s) r)
  | product {a c s r} : Rule (mult a 0 c s r) (run a c s r)
  | group {a b c s r} : Rule (mult a (b+1) c s r) (plus a b c a s r)
  | sum {a b c s r} : Rule (plus a b c 0 s r) (mult a b c s r)
  | unit {a b c d s r} : Rule (plus a b c (d+1) s r) (plus a b (c+1) d s r)
  | erase {b} : Rule (drain (b+1)) (drain b)

def proofLength (n : Nat) := distance Rule (start n n) (drain 0)

theorem forced : Deterministic Rule := by
  intro a b c p q
  cases p <;> cases q <;> rfl

theorem final : Terminal Rule (drain 0) := by
  intro a e
  cases e

end Rewrite

def eleventhEntry := Rewrite.proofLength tenthEntry


end
end TreeColors
