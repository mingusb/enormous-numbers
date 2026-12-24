import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Fintype.EquivFin

/-! First-order formulas on ZFSet at level zero. Variables are indexed by binder depth. -/
namespace Descriptive
inductive SetFormula where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (p : SetFormula)
  | conj (p q : SetFormula)
  | ex (p : SetFormula)
  deriving DecidableEq

def occurs : SetFormula → ℕ → Prop
  | .mem i j, k | .eq i j, k => k=i ∨ k=j
  | .neg p, k => occurs p k
  | .conj p q, k => occurs p k ∨ occurs q k
  | .ex p, k => occurs p (k+1)


/-- Von Neumann natural numbers in Mathlib's model. -/
def zfNumeral : ℕ → ZFSet.{0}
  | 0 => ∅
  | n+1 => insert (zfNumeral n) (zfNumeral n)

lemma numeralMem (a b : ℕ) (h : a < b) : zfNumeral a ∈ zfNumeral b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [zfNumeral,ZFSet.mem_insert_iff]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with u|u
    · exact .inl (congrArg zfNumeral u)
    exact .inr (ih u)

theorem zfNumeralInjective : Function.Injective zfNumeral := by
  intro a b e
  rcases lt_trichotomy a b with l|l|l
  · exact (ZFSet.mem_irrefl _ (e ▸ numeralMem a b l : zfNumeral b ∈ zfNumeral b)).elim
  · exact l
  exact (ZFSet.mem_irrefl _ (e.symm ▸ numeralMem b a l : zfNumeral a ∈ zfNumeral a)).elim

abbrev Assignment := ℕ → ZFSet.{0}

def bindSet (v : ZFSet.{0}) (ρ : Assignment) : Assignment
  | 0 => v
  | n+1 => ρ n

/-- Semantics use equality, membership, negation, conjunction and
existential quantification over sets. No constants or parameters. -/
def satisfiesSet : SetFormula → Assignment → Prop
  | .mem i j, ρ => ρ i ∈ ρ j
  | .eq i j, ρ => ρ i = ρ j
  | .neg p, ρ => ¬ satisfiesSet p ρ
  | .conj p q, ρ => satisfiesSet p ρ ∧ satisfiesSet q ρ
  | .ex p, ρ => ∃ v, satisfiesSet p (bindSet v ρ)

def setNames (p : SetFormula) (n : ℕ) : Prop :=
  (∃ ρ, ρ 0 = zfNumeral n ∧ satisfiesSet p ρ) ∧
    ∀ ρ, satisfiesSet p ρ → ρ 0 = zfNumeral n

/-- No set belongs to the empty set. -/
def emptyFormula := SetFormula.neg (.ex (.mem 0 1))

end Descriptive

