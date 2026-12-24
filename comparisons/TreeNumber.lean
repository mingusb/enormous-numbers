import Naming

/-! Friedman's TREE(3) in the first-order language used by Enormous.allNames.
    Definition: https://fomarchive.ugent.be/2006-March/010279.html
    The comparison applies to the maximum. Its existence is the finite
    form of Kruskal's theorem, independently of the size comparison. -/

namespace TreeNumber
open Descriptive Descriptive.GameComparison
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 600

-- Formulas indexed by depth. A variable records the depth of its binder.
abbrev V := ℕ → ℕ
abbrev F := ℕ → SetFormula
def mem (x y : V) : F := fun d => .mem (x d) (y d)
def eqv (x y : V) : F := fun d => .eq (x d) (y d)
def neg (p : F) : F := fun d => .neg (p d)
def both (p q : F) : F := fun d => .conj (p d) (q d)
def alt (p q : F) := neg (both (neg p) (neg q))
def imp (p q : F) := neg (both p (neg q))
def iffF (p q : F) := both (imp p q) (imp q p)
def someF (p : V → F) : F := fun d => .ex (p (fun k => k-(d+1)) (d+1))
def allF (p : V → F) := neg (someF fun x => neg (p x))
def unary (p : V → F) : SetFormula := p (fun d => d-1) 1

-- Kuratowski pairs, binary and ternary relations.
def pair (p a b : V) : F := allF fun z => iffF (mem z p)
  (alt (allF fun w => iffF (mem w z) (eqv w a))
       (allF fun w => iffF (mem w z) (alt (eqv w a) (eqv w b))))
def rel (r a b : V) : F := someF fun p => both (mem p r) (pair p a b)
def leT (r i x y : V) : F := someF fun p => both (pair p x y) (rel r i p)
def each (v i : V) (p : V → F) := allF fun x => imp (rel v i x) (p x)
def pick (v i : V) (p : V → F) := someF fun x => both (rel v i x) (p x)

-- At zero-based index i choose a nonempty subset of {0,...,i}.
-- A least vertex and linearly ordered predecessor sets make a rooted tree.
-- The three colors are red, blue, and neither.
def tree (v r red blue i : V) : F :=
  both (pick v i fun a => each v i fun x => leT r i a x)
  (each v i fun x =>
    both (alt (mem x i) (eqv x i))
    (both (neg (both (rel red i x) (rel blue i x)))
    (both (leT r i x x)
    (each v i fun y =>
      both (imp (both (leT r i x y) (leT r i y x)) (eqv x y))
      (each v i fun z =>
        both (imp (both (leT r i x y) (leT r i y z)) (leT r i x z))
             (imp (both (leT r i x z) (leT r i y z)) (alt (leT r i x y) (leT r i y x))))))))
def meet (v r i x y z : V) : F :=
  both (both (leT r i z x) (leT r i z y))
    (each v i fun w => imp (both (leT r i w x) (leT r i w y)) (leT r i w z))
def mapped (v i j f : V) (p : V → V → F) :=
  each v i fun x => each v j fun a => imp (rel f x a) (p x a)
-- An injection preserving infima and colors. No sibling order or root constraint.
def embeds (v r red blue i j : V) : F := someF fun f =>
  both (each v i fun x => pick v j fun a => rel f x a)
  (mapped v i j f fun x a =>
    both (iffF (rel red i x) (rel red j a))
    (both (iffF (rel blue i x) (rel blue j a))
    (mapped v i j f fun y b =>
      both (iffF (eqv x y) (eqv a b))
      (mapped v i j f fun z c => imp (meet v r i x y z) (meet v r j a b c)))))
def bad : SetFormula := unary fun n =>
  someF fun v => someF fun r => someF fun red => someF fun blue =>
    allF fun i => imp (mem i n)
      (both (tree v r red blue i)
        (allF fun j => imp (both (mem j n) (mem i j)) (neg (embeds v r red blue i j))))

def BadLen (n : ℕ) := satisfiesSet bad (fun _ => zfNumeral n)
def IsTREE3 (n : ℕ) := BadLen n ∧ ∀ m, BadLen m → m ≤ n

def cap : SetFormula → ℕ
  | .mem i j | .eq i j => max i j + 1
  | .neg p => cap p
  | .conj p q => max (cap p) (cap q)
  | .ex p => cap p - 1

theorem occ {p : SetFormula} {i : ℕ} (h : occurs p i) : i < cap p := by
  induction p generalizing i with
  | mem | eq => simp only [occurs,cap] at *; omega
  | neg p ih => exact ih h
  | conj p q hp hq =>
    rw [cap]
    rcases (show occurs p i ∨ occurs q i from h) with u|u
    · exact lt_of_lt_of_le (hp u) (le_max_left _ _)
    · exact lt_of_lt_of_le (hq u) (le_max_right _ _)
  | ex p ih =>
    have a := ih (i:=i+1) h
    rw [cap]
    omega

theorem agreement (p : SetFormula) (ρ σ : Assignment) (h : ∀ i, i < cap p → ρ i = σ i) :
    satisfiesSet p ρ ↔ satisfiesSet p σ := by
  induction p generalizing ρ σ with
  | mem i j | eq i j =>
    rw [cap] at h
    rw [satisfiesSet,satisfiesSet,h i (by omega),h j (by omega)]
  | neg p ih => exact not_congr (ih ρ σ h)
  | conj p q hp hq =>
    rw [cap] at h
    exact and_congr (hp _ _ fun i hi => h i (by omega)) (hq _ _ fun i hi => h i (by omega))
  | ex p ih =>
    rw [cap] at h
    simp only [satisfiesSet]
    apply exists_congr
    intro z
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)

-- The intersection of the inductive sets.
def natF : SetFormula := unary fun x => allF fun s =>
  imp (both (someF fun z => both (neg (someF fun y => mem y z)) (mem z s))
      (allF fun z => imp (mem z s) (someF fun t => both
        (allF fun y => iffF (mem y t) (alt (eqv y z) (mem y z))) (mem t s)))) (mem x s)
def top : SetFormula := .conj (.eq 0 0) (.conj natF
  (.conj bad (.neg (.ex (.conj (.mem 1 0) (.conj natF bad))))))
theorem rank19 : qr top = 19 := by decide +kernel
theorem one : cap top = 1 := by decide +kernel
theorem oneBad : cap bad = 1 := by decide +kernel
theorem natCheck (ρ : Assignment) : satisfiesSet natF ρ ↔ ∃ n, ρ 0 = zfNumeral n := by
  classical
  have sn (u v : Prop) : ¬ (u ∧ ¬v) ↔ (u → v) := by tauto
  have so (u v : Prop) : ¬ (¬u ∧ ¬v) ↔ (u ∨ v) := by tauto
  have su (p : ZFSet.{0} → Prop) : ¬ (∃ x, ¬ p x) ↔ ∀ x, p x := by simp
  simp only [natF,unary,allF,imp,both,someF,neg,mem,eqv,iffF,alt,satisfiesSet,
    Nat.reduceSub,Nat.reduceAdd,bindSet,su,so,sn,← iff_iff_implies_and_implies]
  constructor
  · intro h
    have u : ρ 0 ∈ ZFSet.range zfNumeral := by
      apply h
      refine ⟨⟨∅, by simp, ZFSet.mem_range.mpr ⟨0,rfl⟩⟩, ?_⟩
      intro x hx
      obtain ⟨m,rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨insert (zfNumeral m) (zfNumeral m), fun _ => ZFSet.mem_insert_iff,
        ZFSet.mem_range.mpr ⟨m+1,rfl⟩⟩
    obtain ⟨n,e⟩ := ZFSet.mem_range.mp u
    exact ⟨n,e.symm⟩
  · rintro ⟨n,en⟩ s ⟨⟨z,hz,h⟩,cl⟩
    rw [en]
    clear en
    induction n with
    | zero =>
      rw [(ZFSet.eq_empty z).mpr (not_exists.mp hz)] at h
      exact h
    | succ n ih =>
      obtain ⟨t,ht,hts⟩ := cl _ ih
      rw [zfNumeral, ← ZFSet.ext (x:=t) (y:=insert (zfNumeral n) (zfNumeral n))
        (fun w => (ht w).trans ZFSet.mem_insert_iff.symm)]
      exact hts

theorem atNumber {ρ : Assignment} {n : ℕ} (h : ρ 0 = zfNumeral n) :
    satisfiesSet bad ρ ↔ BadLen n := by
  apply agreement
  intro i hi
  rw [oneBad] at hi
  obtain rfl : i = 0 := by omega
  exact h

theorem meaning (ρ : Assignment) :
    satisfiesSet top ρ ↔ ∃ n, ρ 0 = zfNumeral n ∧ IsTREE3 n := by
  simp only [top,satisfiesSet,natCheck]
  constructor
  · rintro ⟨_,⟨n,hn⟩,b,no⟩
    refine ⟨n,hn,(atNumber hn).mp b,?_⟩
    intro m hm
    by_contra! lt
    exact no ⟨zfNumeral m, show ρ 0 ∈ zfNumeral m from hn.symm ▸ numeralMem n m lt,
      ⟨m,rfl⟩,(atNumber (ρ:=bindSet (zfNumeral m) ρ) (n:=m) rfl).mpr hm⟩
  · rintro ⟨n,hn,b,hmax⟩
    refine ⟨True.intro,⟨n,hn⟩,(atNumber hn).mpr b,?_⟩
    rintro ⟨y,hy,⟨m,hm⟩,u⟩
    have le := hmax m ((atNumber hm).mp u)
    change ρ 0 ∈ y at hy
    change y = zfNumeral m at hm
    rw [hn,hm] at hy
    obtain ⟨k,lt,e⟩ := (smaller _ _).mp hy
    have := zfNumeralInjective e
    omega

theorem named {n : ℕ} (h : IsTREE3 n) : namedAt Enormous.Dmax n := by
  refine ⟨top, ?_, ?_, ?_⟩
  · rw [rank19,Enormous.Dmax]
    decide
  · intro i
    constructor
    · intro hi
      have l := occ hi
      rw [one] at l
      omega
    · rintro rfl
      exact Or.inl (Or.inl rfl)
  · refine ⟨⟨fun _ => zfNumeral n, rfl,(meaning _).mpr ⟨n,rfl,h⟩⟩,?_⟩
    intro ρ hρ
    obtain ⟨m,hm,u⟩ := (meaning _).mp hρ
    exact hm.trans (congrArg _ (Nat.le_antisymm (h.2 m u.1) (u.2 n h.1)))

theorem allSixteen {n : ℕ} (h : IsTREE3 n) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 16) :
    Sixteen.A i > n := Enormous.allNames (named h) lo hi

#print axioms allSixteen
end TreeNumber
