import Comparisons
import Naming
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Arithmetic of the Japanese Large Number Garden Number (Googology Wiki JA,
page 4273, revision 61601, by P進大好きbot). See README.md for the source.
The universe and truth data are explicit inputs, not postulates.
A row at (i,p) returns the unique numeral if p is a valid definition in
U(CNF(i)), or none otherwise. Absence contributes 0, which leaves the sum
unchanged even when the value 0 is also defined elsewhere.
-/
namespace Garden
open TreeColors Sixteen
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Interpretation := ℕ → ℕ → Option ℕ

def values (I : Interpretation) (n : ℕ) : Finset ℕ :=
  ((Finset.range n).product (Finset.range n)).image
    (fun t => (I t.1 t.2).getD 0)

def step (I : Interpretation) (n : ℕ) := (values I n).sum id

def LargeNumberGardenNumber (I : Interpretation) : ℕ := repeatOp (step I) 10 seed

def NUMBER_1 := LargeNumberGardenNumber
def NUMBER_2 := A 1

/-- A comparison proposition, not an asserted inequality. -/
def test (I : Interpretation) := NUMBER_2 > NUMBER_1 I

theorem firstGreater {I : Interpretation} {b : ℕ}
    (rep : Kinetic.Built (step I) b) (hb : b ≤ 2^63) :
    NUMBER_2 > NUMBER_1 I := by
  unfold NUMBER_2 NUMBER_1 LargeNumberGardenNumber
  exact tenIter (f:=step I) rep hb

theorem namedLE {I : Interpretation} {i p m n : ℕ}
    (hit : I i p = some m) (hi : i < n) (hp : p < n) : m ≤ step I n := by
  have hm : m ∈ values I n := by
    exact Finset.mem_image.mpr ⟨(i,p),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hp⟩, by simp [hit]⟩
  exact Finset.single_le_sum (f:=id) (fun x _ => Nat.zero_le x) hm

/-- If the initial cut includes a formula naming m ≥ s, the sum after
any positive number of iterations is at least m. -/
theorem preserved {I : Interpretation} {s i p m : ℕ}
    (hit : I i p = some m) (hi : i < s) (hp : p < s) (hs : s ≤ m)
    (k : ℕ) : m ≤ repeatOp (step I) (k+1) s := by
  induction k with
  | zero => exact namedLE hit hi hp
  | succ k ih =>
    have h := Nat.le_trans hs ih
    exact namedLE hit (Nat.lt_of_lt_of_le hi h) (Nat.lt_of_lt_of_le hp h)

theorem opposite {I : Interpretation} {i p m : ℕ}
    (hit : I i p = some m) (hi : i < seed) (hp : p < seed)
    (hs : seed ≤ m) (high : A 16 < m) :
    NUMBER_1 I > A 16 :=
  Nat.lt_of_lt_of_le high (preserved hit hi hp hs 9)

theorem comparisonFails {I : Interpretation} {i p m : ℕ}
    (hit : I i p = some m) (hi : i < seed) (hp : p < seed)
    (hs : seed ≤ m) (high : A 16 < m) :
    ¬ test I :=
  Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_trans (strict (i:=1) (j:=16)
    (by decide) (by decide) (by decide)) (opposite hit hi hp hs high)))

/-- Last input to the defining sum. -/
def lastInput (I : Interpretation) := repeatOp (step I) 9 seed

/-- An exact description of the positive summands. Invalid codes and failed
    or nonnumerical definitions add at most a zero to the finite set. -/
theorem summand {I : Interpretation} {n m : ℕ} (pos : 0 < m) :
    m ∈ values I n ↔ ∃ i < n, ∃ p < n, I i p = some m := by
  constructor
  · intro h
    obtain ⟨⟨i,p⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hi,hp⟩ := Finset.mem_product.mp hp
    refine ⟨i,Finset.mem_range.mp hi,p,Finset.mem_range.mp hp,?_⟩
    change (I i p).getD 0 = m at he
    cases e : I i p with
    | none => rw [e] at he; exact (Nat.ne_of_gt pos he.symm).elim
    | some a => rw [e] at he; exact congrArg some he
  · rintro ⟨i,hi,p,hp,e⟩
    exact Finset.mem_image.mpr ⟨(i,p),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hp⟩, by simp [e]⟩

theorem rangeSum (d : ℕ) : (Finset.range d).sum id < 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ]
    change (Finset.range d).sum id + d < 2^d * 2
    have h : d < 2^d := Nat.lt_two_pow_self
    omega

theorem singleSum (n : Nat) {I : Interpretation} {d : ℕ} (hd : 0 < d)
    (out : ∀ i < n, ∀ p < n, ∀ m, I i p = some m → m < d) :
    step I n < 2^d := by
  have sub : values I (n) ⊆ Finset.range d := by
    intro m hm
    apply Finset.mem_range.mpr
    rcases Nat.eq_zero_or_pos m with z|pos
    · exact z.symm ▸ hd
    obtain ⟨i,hi,p,hp,e⟩ := (summand (I:=I) (n:=n) pos).mp hm
    exact out i hi p hp m e
  exact Nat.lt_of_le_of_lt (Finset.sum_le_sum_of_subset (f:=id) sub) (rangeSum d)

/-- Only the tenth sum matters. The hypothesis bounds individual outputs
    of the source interpretation. No circuit for the iteration is needed. -/
theorem lastSum {I : Interpretation} {d : ℕ} (hd : 0 < d)
    (out : ∀ i < lastInput I, ∀ p < lastInput I, ∀ m, I i p = some m → m < d) :
    LargeNumberGardenNumber I < 2^d := by
  unfold LargeNumberGardenNumber
  rw [show (10 : Nat) = 9 + 1 from rfl, repeatOp]
  exact singleSum (I:=I) (d:=d) (lastInput I) hd out

def cutoff : ℕ := 2^(2^Enormous.rankLimit)

theorem allSixteen {I : Interpretation} (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 16)
    (out : ∀ i < lastInput I, ∀ p < lastInput I, ∀ m, I i p = some m → m < cutoff) :
    A j > LargeNumberGardenNumber I :=
  Nat.lt_trans (lastSum (Nat.pow_pos (by decide : 0 < 2)) out)
    (Enormous.allSizes j lo hi)

theorem obstruction {I : Interpretation} (h : A 1 ≤ LargeNumberGardenNumber I) :
    ∃ i < lastInput I, ∃ p < lastInput I, ∃ m, I i p = some m ∧ cutoff ≤ m := by
  classical
  by_contra missing
  apply (Nat.not_lt_of_ge h)
  apply allSixteen 1 (by decide) (by decide)
  intro i hi p hp m he
  exact Nat.lt_of_not_ge (fun big => missing ⟨i,hi,p,hp,m,he,big⟩)

/- The source first tests uniqueness among all objects in U(CNF(i)),
   then requires that the unique object be a natural number. The satisfaction
   relation is indexed by i and the source's MetaCode p. It is false on
   invalid codes. Its actual interpretation remains a parameter. -/
namespace Source
universe u
structure Semantics where
  Domain : ℕ → Type u
  numeral : ∀ i, ℕ → Domain i
  injective : ∀ i, Function.Injective (numeral i)
  holds : ∀ i, ℕ → Domain i → Prop

def names (S : Semantics) (i p m : ℕ) : Prop :=
  S.holds i p (S.numeral i m) ∧ ∀ y, S.holds i p y → y = S.numeral i m

theorem unique {S : Semantics} {i p m n : ℕ} (a : names S i p m)
    (b : names S i p n) : m = n :=
  S.injective i (b.2 _ a.1)

open Classical in
def lookup (S : Semantics) : Interpretation := fun i p =>
  if h : ∃ m, names S i p m then some (choose h) else none

theorem lookup_iff (S : Semantics) (i p m : ℕ) :
    lookup S i p = some m ↔ names S i p m := by
  unfold lookup
  split
  next h =>
    constructor
    · intro e
      have u : Classical.choose h = m := Option.some.inj e
      rw [← u]
      exact Classical.choose_spec h
    · intro n
      exact congrArg some (unique (Classical.choose_spec h) n)
  next h =>
    exact ⟨fun e => (nomatch e), fun n => (h ⟨m,n⟩).elim⟩

theorem summands (S : Semantics) (n m : ℕ) (pos : m > 0) :
    m ∈ values (lookup S) n ↔ ∃ i < n, ∃ p < n, names S i p m := by
  rw [summand pos]
  simp only [lookup_iff]

def G (S : Semantics) : ℕ := LargeNumberGardenNumber (lookup S)

theorem direct (S : Semantics) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 16)
    (bound : ∀ i < lastInput (lookup S), ∀ p < lastInput (lookup S),
      ∀ m, names S i p m → cutoff > m) : A j > G S := by
  apply allSixteen (I:=lookup S) j lo hi
  intro i a p b m e
  exact bound i a p b m ((lookup_iff S i p m).mp e)

end Source

end
end Garden
#print axioms Garden.firstGreater
#print axioms Garden.opposite
#print axioms Garden.comparisonFails


#print axioms Garden.allSixteen
#print axioms Garden.obstruction

#print axioms Garden.Source.summands
#print axioms Garden.Source.direct
