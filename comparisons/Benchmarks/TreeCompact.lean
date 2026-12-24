import TreeKruskal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fintype.Pi
/-! Only finitely many labelled trees are visible at a given index.
An ultrafilter selects compatible entries from arbitrarily long sequences.
Kruskal rules out the resulting infinite bad sequence. -/
namespace TreeExistence
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open SetCoding (N)
open Filter

namespace T
def Limited (t : T) (i : ℕ) := ∀ x ∈ t.v, ∃ k : Fin (i+1), x = N k.val
abbrev Key (i : ℕ) := Fin (i+1) → Bool × Color × (Fin (i+1) → Bool)
def key (i : ℕ) (t : T) : Key i := fun k =>
  (decide (N k.val ∈ t.v),t.col (N k.val),fun l => decide (t.rel (N k.val) (N l.val)))

theorem equivalent {s t : T} {i : ℕ} (hs : s.Limited i) (ht : t.Limited i)
    (e : key i s = key i t) : Emb s t := by
  have equal (k : Fin (i+1)) :
      (N k.val ∈ s.v ↔ N k.val ∈ t.v) ∧ s.col (N k.val) = t.col (N k.val) ∧
        ∀ l : Fin (i+1), (s.rel (N k.val) (N l.val) ↔ t.rel (N k.val) (N l.val)) := by
    have a := congrFun e k
    simp only [key,Prod.mk.injEq,decide_eq_decide] at a
    exact ⟨a.1,a.2.1,fun l => decide_eq_decide.mp (congrFun a.2.2 l)⟩
  have fwd (x : Z) (hx : x ∈ s.v) : x ∈ t.v := by
    obtain ⟨k,rfl⟩ := hs x hx
    exact (equal k).1.mp hx
  have rev (x : Z) (hx : x ∈ t.v) : x ∈ s.v := by
    obtain ⟨k,rfl⟩ := ht x hx
    exact (equal k).1.mpr hx
  have rel {x y : Z} (hx : x ∈ s.v) (hy : y ∈ s.v) : s.rel x y ↔ t.rel x y := by
    obtain ⟨k,rfl⟩ := hs x hx
    obtain ⟨l,rfl⟩ := hs y hy
    exact (equal k).2.2 l
  refine ⟨id,fwd,?_,fun _ _ _ _ h => h,?_⟩
  · intro x hx
    obtain ⟨k,rfl⟩ := hs x hx
    exact (equal k).2.1.symm
  · rintro x hx y hy z hz ⟨⟨a,b⟩,c⟩
    exact ⟨⟨(rel hz hx).mp a,(rel hz hy).mp b⟩,fun w hw p q =>
      (rel (rev w hw) hz).mp (c _ (rev w hw) ((rel (rev w hw) hx).mpr p) ((rel (rev w hw) hy).mpr q))⟩

def Avoids (n : ℕ) (f : ℕ → T) :=
  (∀ i < n, (f i).Limited i) ∧ ∀ i < n, ∀ j < n, i < j → ¬ Emb (f i) (f j)

theorem bound : ∃ k : ℕ, ∀ n : ℕ, ∀ f, Avoids n f → n ≤ k := by
  by_contra! h
  choose len seq good long using h
  let U : Filter ℕ := (hyperfilter ℕ).toFilter
  have inst : U.NeBot := by unfold U; infer_instance
  have larger (i : ℕ) : ∀ᶠ n in U, i < len n :=
    ((eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop).mono
      fun n le => lt_of_le_of_lt le (long n)
  have stable (i : ℕ) : ∃ a : Key i, ∀ᶠ n in U, key i (seq n i) = a := by
    apply (Ultrafilter.eventually_exists_iff (f:=hyperfilter ℕ) (P:=fun a n => key i (seq n i) = a)).mp
    exact Eventually.of_forall (fun _ => ⟨_,rfl⟩)
  choose code fixed using stable
  have found (i : ℕ) : ∃ n, key i (seq n i) = code i ∧ i < len n :=
    ((fixed i).and (larger i)).exists
  choose pick same using found
  obtain ⟨i,j,hij,emb⟩ := kruskal fun i => seq (pick i) i
  obtain ⟨n,⟨ei,ej⟩,jn⟩ := (((fixed i).and (fixed j)).and (larger j)).exists
  have h₁ := equivalent ((good n).1 i (hij.trans jn)) ((good (pick i)).1 _ (same i).2)
    (ei.trans (same i).1.symm)
  have h₂ := equivalent ((good (pick j)).1 _ (same j).2) ((good n).1 _ jn)
    ((same j).1.trans ej.symm)
  exact (good n).2 i (hij.trans jn) j jn hij (TreeExistence.chain h₁ (TreeExistence.chain emb h₂))

#print axioms bound
end T

end
end TreeExistence
