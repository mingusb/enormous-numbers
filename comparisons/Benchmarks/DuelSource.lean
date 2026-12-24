import Duel
/-! Agustín Rayo, Big Number Duel, §2, formal winning entry.
https://web.mit.edu/arayo/www/bignums.html
This file uses x₁, arbitrary named binders and xᵢ-variant assignments.
The correspondence below justifies the indexed implementation in Duel.
-/
namespace Duel.Source
open Completion.Protection.Direct.Compact.Certification
set_option autoImplicit false
set_option maxHeartbeats 2400000
abbrev Z := ZFSet.{0}
inductive Form where
 | mem (i j : ℕ)
 | eq (i j : ℕ)
 | neg (q : Form)
 | conj (p q : Form)
 | ex (i : ℕ) (p : Form)

def length : Form → ℕ
 | .mem .. | .eq .. => 3
 | .neg p => length p + 3
 | .conj p q => length p + length q + 3
 | .ex _ p => length p + 4

def free : Form → ℕ → Prop
 | .mem i j,k | .eq i j,k => k = i ∨ k = j
 | .neg p,k => free p k
 | .conj p q,k => free p k ∨ free q k
 | .ex i p,k => k ≠ i ∧ free p k

def Variant (i : ℕ) (s t : Assignment) := ∀ j, j ≠ i → t j = s j
def clauses (R : Form → Assignment → Prop) : Prop :=
 (∀ i j t, R (.mem i j) t ↔ t i ∈ t j) ∧
 (∀ i j t, R (.eq i j) t ↔ t i = t j) ∧
 (∀ p t, R (.neg p) t ↔ ¬ R p t) ∧
 (∀ p q t, R (.conj p q) t ↔ R p t ∧ R q t) ∧
 (∀ i p t, R (.ex i p) t ↔ ∃ u, Variant i t u ∧ R p u)
def Sat (p : Form) (s : Assignment) := ∀ R, clauses R → R p s

def names (p : Form) (m : ℕ) :=
 (∃ s, s 1 = zfNumeral m ∧ Sat p s) ∧ ∀ t, Sat p t → t 1 = zfNumeral m
def eligible (m : ℕ) :=
 ∃ p, length p < 10^100 ∧ (∀ i, free p i ↔ i = 1) ∧ names p m
def Winning (r : ℕ) := IsLeast {r : ℕ | ∀ m, eligible m → r > m} r

def put (s : Assignment) (i : ℕ) (v : Z) : Assignment := fun j => if j = i then v else s j
def meaning : Form → Assignment → Prop
 | .mem i j,s => s i ∈ s j
 | .eq i j,s => s i = s j
 | .neg p,s => ¬ meaning p s
 | .conj p q,s => meaning p s ∧ meaning q s
 | .ex i p,s => ∃ x, meaning p (put s i x)

theorem variant_iff (i : ℕ) (s : Assignment) (P : Assignment → Prop) :
   (∃ u, Variant i s u ∧ P u) ↔ (∃ x, P (put s i x)) := by
  constructor
  · rintro ⟨u,h,v⟩
    have eq : put s i (u i) = u := by
      funext j
      unfold put
      split
      · next e => rw [e]
      · next e => exact (h j e).symm
    exact ⟨u i,eq.symm ▸ v⟩
  · rintro ⟨x,h⟩
    exact ⟨_,fun j d => by simp [put,d],h⟩

theorem agrees (R : Form → Assignment → Prop) (c : clauses R) (p : Form) (s : Assignment) :
    R p s ↔ meaning p s := by
  obtain ⟨a,b,n,c,e⟩ := c
  induction p generalizing s with
  | mem i j => exact a i j s
  | eq i j => exact b i j s
  | neg p ih => rw [n,meaning,ih]
  | conj p q ih jh => rw [c,meaning,ih,jh]
  | ex i p ih =>
    rw [e,variant_iff,meaning]
    exact exists_congr fun x => ih _
theorem sat (p : Form) (s : Assignment) : Sat p s ↔ meaning p s := by
  have act : clauses meaning :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl,fun i p t => (variant_iff i t (meaning p)).symm⟩
  exact ⟨fun h => h _ act, fun h R c => (agrees R c p s).mpr h⟩

theorem local_truth (p : Form) (s t : Assignment)
    (h : ∀ i, free p i → s i = t i) : meaning p s ↔ meaning p t := by
  induction p generalizing s t with
  | mem i j | eq i j =>
    rw [meaning,meaning,h i (Or.inl rfl),h j (Or.inr rfl)]
  | neg p ih => exact not_congr (ih _ _ h)
  | conj p q ih jh =>
    exact and_congr (ih _ _ fun i hi => h i (Or.inl hi))
      (jh _ _ fun i hi => h i (Or.inr hi))
  | ex i p ih =>
    rw [meaning,meaning]
    apply exists_congr
    intro x
    apply ih
    intro j hj
    by_cases d : j = i
    · simp [put,d]
    · simp [put,d,h j ⟨d,hj⟩]

def shift (r : ℕ → ℕ) (i j : ℕ) := if j=i then 0 else r j + 1
def indices (r : ℕ → ℕ) : Form → RayoForm
 | .mem i j => .mem (r i) (r j)
 | .eq i j => .eq (r i) (r j)
 | .neg p => .neg (indices r p)
 | .conj p q => .conj (indices r p) (indices r q)
 | .ex i p => .ex (indices (shift r i) p)
theorem symbol_count (p : Form) (r : ℕ → ℕ) : symbols (indices r p) = length p := by
  induction p generalizing r <;> simp_all [indices,symbols,length]

theorem free_indices (p : Form) (r : ℕ → ℕ) (k : ℕ) :
    occurs (indices r p) k ↔ ∃ j, free p j ∧ r j = k := by
  induction p generalizing k r with
  | mem i j | eq i j =>
    simp only [indices,occurs,free,or_and_right,exists_or]
    simp [eq_comm]
  | neg p ih => exact ih r k
  | conj p q ih jh =>
    simp only [indices,occurs,free,ih,jh,or_and_right,exists_or]
  | ex i p ih =>
    rw [indices,occurs,ih]
    apply exists_congr
    intro j
    by_cases e : j = i <;> simp [shift,free,e]

theorem semantics (p : Form) (r : ℕ → ℕ) (s : Assignment) :
    meaning p (s ∘ r) ↔ satisfiesSet (indices r p) s := by
  induction p generalizing r s with
  | mem i j | eq i j => rfl
  | neg p ih => exact not_congr (ih _ _)
  | conj p q ih jh => exact and_congr (ih _ _) (jh _ _)
  | ex i p ih =>
    rw [meaning,indices,satisfiesSet]
    apply exists_congr
    intro x
    have E : put (s ∘ r) i x = bindSet x s ∘ shift r i := by
      funext j
      by_cases h : j=i <;> simp [h,put,shift,bindSet]
    rw [E,ih]

def root (p : Form) := indices (fun _ => 0) p
theorem names_iff (p : Form) (m : ℕ) (one : ∀ i, free p i ↔ i = 1) :
    names p m ↔ Duel.names (root p) m := by
  have T (s t : Assignment) (he : s 1 = t 0) : Sat p s ↔ Duel.Sat (root p) t := by
    rw [sat,Duel.sat_iff,root,← semantics]
    refine local_truth p _ _ ?_
    intro i hi
    rw [(one i).mp hi]
    exact he
  constructor
  · rintro ⟨⟨s,e,h⟩,u⟩
    exact ⟨⟨fun _ => s 1,e,(T s _ rfl).mp h⟩,
      fun t d => u (fun _ => t 0) ((T _ t rfl).mpr d)⟩
  · rintro ⟨⟨s,e,h⟩,u⟩
    exact ⟨⟨fun _ => s 0,e,(T _ s rfl).mpr h⟩,
      fun t d => u (fun _ => t 1) ((T t _ rfl).mp d)⟩

-- Recover ordinary variables from binder positions. At depth d the new
-- binder is x_(d+2), distinct from x₁ and all d enclosing binders.
def vars : ℕ → ℕ → ℕ
 | 0,_ => 1
 | d+1,0 => d+2
 | d+1,k+1 => vars d k
theorem below (d k : ℕ) : vars d k < d+2 := by
  induction d generalizing k with
  | zero => simp [vars]
  | succ d ih =>
    cases k with
    | zero => simp [vars]
    | succ k => exact Nat.lt_succ_of_lt (ih k)

def named (d : ℕ) : RayoForm → Form
 | .mem i j => .mem (vars d i) (vars d j)
 | .eq i j => .eq (vars d i) (vars d j)
 | .neg p => .neg (named d p)
 | .conj p q => .conj (named d p) (named d q)
 | .ex p => .ex (d+2) (named (d+1) p)
theorem free_bound (p : RayoForm) (d i : ℕ) (h : free (named d p) i) :
    1 ≤ i ∧ i < d+2 := by
  have lower (n k : ℕ) : 1 ≤ vars n k := by
    induction n generalizing k with
    | zero => simp [vars]
    | succ n ih => cases k <;> simp [vars,ih]
  induction p generalizing d i with
  | mem k j | eq k j =>
    rcases (show i = vars d k ∨ i = vars d j from h) with rfl|rfl
    all_goals exact ⟨lower _ _,below _ _⟩
  | neg p ih => exact ih _ _ h
  | conj p q ih jh =>
    rw [named,free] at h
    exact h.elim (ih _ _) (jh _ _)
  | ex p ih =>
    rw [named,free] at h
    have := ih _ _ h.2
    omega

theorem inverse (p : RayoForm) (d : ℕ) (r : ℕ → ℕ)
    (ok : ∀ i, occurs p i → r (vars d i) = i) : indices r (named d p) = p := by
  induction p generalizing d r with
  | mem i j | eq i j =>
    rw [named,indices,ok i (Or.inl rfl),ok j (Or.inr rfl)]
  | neg p ih => rw [named,indices,ih _ _ ok]
  | conj p q ih jh =>
    rw [named,indices,ih _ _ (fun i h => ok i (Or.inl h)),
      jh _ _ (fun i h => ok i (Or.inr h))]
  | ex p ih =>
    rw [named,indices]
    apply congrArg RayoForm.ex
    apply ih
    intro i h
    cases i with
    | zero => simp [vars,shift]
    | succ i => rw [vars,shift,ite_eq_right (below d i).ne,ok i h]

theorem correspondence (m : ℕ) : eligible m ↔ Duel.eligible m := by
  constructor
  · rintro ⟨p,small,only,holds⟩
    refine ⟨root p,by rwa [root,symbol_count],?_,(names_iff _ _ only).mp holds⟩
    intro k
    rw [root,free_indices]
    simp [only,eq_comm]
  · rintro ⟨p,small,only,holds⟩
    have hp : root (named 0 p) = p :=
      inverse _ _ _ fun i h => ((only i).mp h).symm
    have one : ∀ j, free (named 0 p) j ↔ j=1 := by
      intro j
      constructor
      · intro f
        have := free_bound _ _ _ f
        omega
      · rintro rfl
        have occ := (only 0).mpr rfl
        rw [←hp,root,free_indices] at occ
        obtain ⟨j,f,_⟩ := occ
        have := free_bound _ _ _ f
        obtain rfl : j = 1 := by omega
        exact f
    refine ⟨named 0 p,?_,one,(names_iff _ _ one).mpr ?_⟩
    · rw [←symbol_count _ (fun _ => 0)]
      change symbols (root (named 0 p)) < 10^100
      rwa [hp]
    · rwa [hp]

theorem faithful : Winning rayoBits := by
  simpa only [Winning,correspondence] using Duel.winningEntry
#print axioms faithful
end Duel.Source
