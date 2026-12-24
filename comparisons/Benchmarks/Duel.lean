import RankRayoModel

/- Agustín Rayo, Big Number Duel, formal winning entry.
   Bound variables use their binder distance. Index zero at the outermost
   level represents x_1. Quantification over T is external to the first-order
   formula, just as the universal relation quantifier in Sat is external.
   Membership and assignments below are those of Mathlib's ZFSet.{0}. -/
namespace Duel
open Completion.Protection.Direct.Compact.Certification

def Clauses (T : RayoForm → Assignment → Prop) : Prop :=
  (∀ i j s, T (.mem i j) s ↔ s i ∈ s j) ∧
  (∀ i j s, T (.eq i j) s ↔ s i = s j) ∧
  (∀ p s, T (.neg p) s ↔ ¬ T p s) ∧
  (∀ p q s, T (.conj p q) s ↔ T p s ∧ T q s) ∧
  (∀ p s, T (.ex p) s ↔ ∃ v, T p (bindSet v s))

def Sat (p : RayoForm) (s : Assignment) : Prop :=
  ∀ T, Clauses T → T p s

theorem actual : Clauses satisfiesSet := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> simp only [satisfiesSet]

theorem agree (T : RayoForm → Assignment → Prop) (h : Clauses T)
    (p : RayoForm) (s : Assignment) : T p s ↔ satisfiesSet p s := by
  obtain ⟨m,e,n,c,q⟩ := h
  induction p generalizing s with
  | mem i j => rw [m,satisfiesSet]
  | eq i j => rw [e,satisfiesSet]
  | neg p ih => rw [n,satisfiesSet,ih]
  | conj p r hp hr => rw [c,satisfiesSet,hp,hr]
  | ex p ih =>
    rw [q,satisfiesSet]
    exact exists_congr fun v => ih (bindSet v s)

theorem sat_iff (p : RayoForm) (s : Assignment) :
    Sat p s ↔ satisfiesSet p s :=
  ⟨fun a => a _ actual, fun a T h => (agree T h p s).mpr a⟩

def names (p : RayoForm) (m : ℕ) : Prop :=
  (∃ s, s 0 = zfNumeral m ∧ Sat p s) ∧ ∀ s, Sat p s → s 0 = zfNumeral m

def eligible (m : ℕ) : Prop :=
  ∃ p, symbols p < 10^100 ∧ (∀ i, occurs p i ↔ i = 0) ∧ names p m

theorem eligible_iff (m : ℕ) : eligible m ↔ namedUnder mathlibSets (10^100) m := by
  simp only [eligible, names, sat_iff, namedUnder, qualifies, mathlibSets, setNames, and_assoc]

theorem winningEntry : IsLeast {k : ℕ | ∀ m, eligible m → k > m} rayoBits := by
  simp only [eligible_iff]
  exact rayoBitsLeast

#print axioms sat_iff
#print axioms winningEntry
end Duel
