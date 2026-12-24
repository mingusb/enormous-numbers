import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Fintype.EquivFin

/- Existing comparison standard extracted from the completion study. -/

/- RankArchive.lean -/
namespace Completion.Protection.Direct.Compact.Certification
variable {n m k r j : ℕ}

/-- A finite family of expressions with a specified denotation relation.
This also models a historical snapshot if all its events are supplied.
For Rayo's bound, the index set is a finite family of formulas. -/
structure Archive where
  count : ℕ
  denotes : Fin count → ℕ → Prop

variable (A : Archive)

/-- Keep an exact denotation only when it is unique. -/
def expressed (x : ℕ) : Prop :=
  ∃ i, A.denotes i x ∧ ∀ y, A.denotes i y → y = x

noncomputable def eventValue (i : Fin A.count) : ℕ := by
  classical
  exact if h : ∃! x, A.denotes i x then Classical.choose h else 0

/-- Largest uniquely expressed integer. Zero also covers an empty archive.
The denotation relation is a parameter of the theorem. -/
noncomputable def recordBits : ℕ := Finset.univ.sup (eventValue A)

lemma valueIsNamed (i : Fin A.count) :
    eventValue A i = 0 ∨ expressed A (eventValue A i) := by
  classical
  unfold eventValue
  split
  next h => exact .inr ⟨i,Classical.choose_spec h⟩
  next => exact .inl rfl

lemma boundedEvent (x : ℕ) (h : expressed A x) : x ≤ recordBits A := by
  classical
  obtain ⟨i,h,only⟩ := h
  have u : ∃! v, A.denotes i v := ⟨x,h,only⟩
  have a : eventValue A i = x := by
    rw [eventValue,dite_eq_left u]
    exact only _ (Classical.choose_spec u).1
  rw [←a]
  exact Finset.le_sup (f:=eventValue A) (Finset.mem_univ i)

theorem recordCharacterization (k : ℕ) :
    recordBits A ≤ k ↔ ∀ x, expressed A x → x ≤ k := by
  constructor
  · exact fun h x u => (boundedEvent A x u).trans h
  intro h
  apply Finset.sup_le
  intro i _
  rcases valueIsNamed A i with z|z
  · exact z.le.trans (Nat.zero_le k)
  exact h _ z

theorem actualMaximum (h : ∃ x, expressed A x) :
    IsGreatest {x | expressed A x} (recordBits A) := by
  refine ⟨?_,fun x u => boundedEvent A x u⟩
  by_cases p : recordBits A = 0
  · obtain ⟨x,u⟩ := h
    have e : x = recordBits A := by have := boundedEvent A x u; omega
    exact e ▸ u
  have t : Finset.univ.Nonempty (α:=Fin A.count) := by
    obtain ⟨_,i,_⟩ := h
    exact ⟨i,Finset.mem_univ _⟩
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup _ t (eventValue A)
  change recordBits A = eventValue A i at e
  rw [e]
  exact (valueIsNamed A i).resolve_left (fun z => p (e.trans z))

end Completion.Protection.Direct.Compact.Certification

/- RankRayoSyntax.lean -/
namespace Completion.Protection.Direct.Compact.Certification
variable {n m k r j : ℕ}

/- Rayo, MIT Big Number Duel, 26 January 2007, formal winning entry.
https://web.mit.edu/arayo/www/bignums.html
Use de Bruijn indices. At top level index zero denotes the sole free
variable x₁. Within a binder it denotes that binder's variable.
Count a variable occurrence as one symbol and count parentheses. -/
inductive RayoForm where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (p : RayoForm)
  | conj (p q : RayoForm)
  | ex (p : RayoForm)
  deriving DecidableEq

def symbols : RayoForm → ℕ
  | .mem .. | .eq .. => 3
  | .neg p => symbols p + 3
  | .conj p q => symbols p + symbols q + 3
  | .ex p => symbols p + 4

def occurs : RayoForm → ℕ → Prop
  | .mem i j, k | .eq i j, k => k=i ∨ k=j
  | .neg p, k => occurs p k
  | .conj p q, k => occurs p k ∨ occurs q k
  | .ex p, k => occurs p (k+1)

def qualifies (limit : ℕ) (p : RayoForm) : Prop :=
  symbols p < limit ∧ ∀ i, occurs p i ↔ i=0

/-- An upper envelope for the syntactically available formulas.
Only finitely many names for variables matter after bound renaming. -/
def formPool : ℕ → ℕ → Finset RayoForm
  | 0, _ => ∅
  | n+1, k =>
    let v := Finset.range k
    let f := formPool n k
    Finset.image₂ RayoForm.mem v v ∪ Finset.image₂ RayoForm.eq v v ∪
      f.image RayoForm.neg ∪ Finset.image₂ RayoForm.conj f f ∪
        (formPool n (k+1)).image RayoForm.ex

theorem poolCovers (p : RayoForm) (n k : ℕ) (h : symbols p < n)
    (a : ∀ i, occurs p i → i < k) : p ∈ formPool n k := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    rw [formPool]
    simp only [Finset.mem_union]
    cases p with
    | mem i j =>
      exact .inl (.inl (.inl (.inl (Finset.mem_image₂.mpr
        ⟨i,Finset.mem_range.mpr (a _ (.inl rfl)),j,Finset.mem_range.mpr (a _ (.inr rfl)),rfl⟩))))
    | eq i j =>
      exact .inl (.inl (.inl (.inr (Finset.mem_image₂.mpr
        ⟨i,Finset.mem_range.mpr (a _ (.inl rfl)),j,Finset.mem_range.mpr (a _ (.inr rfl)),rfl⟩))))
    | neg p =>
      rw [symbols] at h
      exact .inl (.inl (.inr (Finset.mem_image_of_mem _ (ih p k (by omega) a))))
    | conj p q =>
      rw [symbols] at h
      exact .inl (.inr (Finset.mem_image₂.mpr
        ⟨p,ih p k (by omega) (fun i t => a i (.inl t)),
         q,ih q k (by omega) (fun i t => a i (.inr t)),rfl⟩))
    | ex p =>
      rw [symbols] at h
      refine .inr (Finset.mem_image_of_mem _ (ih p (k+1) (by omega) ?_))
      intro i t
      cases i with
      | zero => omega
      | succ i => exact Nat.succ_lt_succ (a i t)

theorem coveredFormula (n : ℕ) (p : RayoForm) (a : qualifies n p) :
    p ∈ formPool n 1 :=
  poolCovers p n 1 a.1 (fun i t => by rw [(a.2 i).mp t];decide)

end Completion.Protection.Direct.Compact.Certification


/- RankRayoLimit.lean -/
namespace Completion.Protection.Direct.Compact.Certification
variable {n m k r j : ℕ}

/-- An interpretation supplies the primitive naming relation. For set
semantics it demands uniqueness among *all* possible sets. -/
structure RayoInterpretation where
  names : RayoForm → ℕ → Prop
  unique : ∀ p n m, names p n → names p m → n=m

variable (U : RayoInterpretation)

def namedUnder (limit x : ℕ) := ∃ p, qualifies limit p ∧ U.names p x

noncomputable def languagePool (limit : ℕ) : Archive :=
  let X := ↥(formPool limit 1)
  ⟨Fintype.card X,fun i x =>
    let p := ((Fintype.equivFin X).symm i).val
    qualifies limit p ∧ U.names p x⟩

theorem inLanguage (limit x : ℕ) :
    expressed (languagePool U limit) x ↔ namedUnder U limit x := by
  let X := ↥(formPool limit 1)
  let e := (Fintype.equivFin X).symm
  constructor
  · rintro ⟨i,h,_⟩
    exact ⟨(e i).val,h⟩
  rintro ⟨p,h,v⟩
  let a : X := ⟨p,coveredFormula limit p h⟩
  refine ⟨e.symm a,?_,?_⟩
  · change qualifies limit (e (e.symm a)).val ∧ U.names (e (e.symm a)).val x
    rw [Equiv.apply_symm_apply]
    exact ⟨h,v⟩
  intro y u
  change qualifies limit (e (e.symm a)).val ∧ U.names (e (e.symm a)).val y at u
  rw [Equiv.apply_symm_apply] at u
  exact U.unique p y x u.2 v

/-- A strict upper bound on every uniquely denoted finite number. -/
noncomputable def rayoAt (limit : ℕ) := recordBits (languagePool U limit) + 1

theorem rayoDominates (limit x : ℕ) (h : namedUnder U limit x) :
    x < rayoAt U limit :=
  Nat.lt_succ_of_le (boundedEvent _ _ ((inLanguage U _ _).mpr h))

theorem rayoLeast (limit : ℕ) (h : namedUnder U limit 0) :
    IsLeast {b : ℕ | ∀ x, namedUnder U limit x → x < b} (rayoAt U limit) := by
  refine ⟨rayoDominates U limit,?_⟩
  intro b ub
  have v := actualMaximum (languagePool U limit)
    ⟨0,(inLanguage U limit _).mpr h⟩
  exact ub _ ((inLanguage U limit _).mp v.1)

/-- Strict cutoff in the formal MIT entry. -/
noncomputable def rayoNumber := rayoAt U (10^100)

theorem rayoSpecification (h : namedUnder U (10^100) 0) :
    IsLeast {b : ℕ | ∀ x, namedUnder U (10^100) x → x < b} (rayoNumber U) :=
  rayoLeast U _ h

end Completion.Protection.Direct.Compact.Certification


/- RankRayoModel.lean -/
namespace Completion.Protection.Direct.Compact.Certification
variable {n m k r j : ℕ}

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
def satisfiesSet : RayoForm → Assignment → Prop
  | .mem i j, ρ => ρ i ∈ ρ j
  | .eq i j, ρ => ρ i = ρ j
  | .neg p, ρ => ¬ satisfiesSet p ρ
  | .conj p q, ρ => satisfiesSet p ρ ∧ satisfiesSet q ρ
  | .ex p, ρ => ∃ v, satisfiesSet p (bindSet v ρ)

def setNames (p : RayoForm) (n : ℕ) : Prop :=
  (∃ ρ, ρ 0 = zfNumeral n ∧ satisfiesSet p ρ) ∧
    ∀ ρ, satisfiesSet p ρ → ρ 0 = zfNumeral n

def mathlibSets : RayoInterpretation where
  names := setNames
  unique := by
    intro p n m h t
    obtain ⟨ρ,v,s⟩ := h.1
    exact zfNumeralInjective (v.symm.trans (t.2 ρ s))

/-- No set belongs to the empty set. -/
def emptyFormula := RayoForm.neg (.ex (.mem 0 1))

theorem namesZero (limit : ℕ) (big : 10 < limit) :
    namedUnder mathlibSets limit 0 := by
  refine ⟨emptyFormula,⟨big,?_⟩,?_⟩
  · intro i
    change i+1=0 ∨ i+1=1 ↔ i=0
    omega
  change setNames emptyFormula 0
  refine ⟨⟨fun _ => ∅,rfl,?_⟩,?_⟩
  · change ¬ ∃ y : ZFSet.{0}, y ∈ (∅ : ZFSet.{0})
    exact fun ⟨y,v⟩ => ZFSet.notMem_empty y v
  intro ρ t
  change ¬ ∃ y, y ∈ ρ 0 at t
  exact (ZFSet.eq_empty _).mpr (fun y h => t ⟨y,h⟩)

/-- Lean's particular set model is explicit. No absoluteness across
set universes is assumed. -/
noncomputable def rayoBits := rayoNumber mathlibSets

theorem rayoBitsLeast :
    IsLeast {b : ℕ | ∀ x, namedUnder mathlibSets (10^100) x → x < b} rayoBits :=
  rayoSpecification mathlibSets (namesZero _ (by decide +kernel))

end Completion.Protection.Direct.Compact.Certification

