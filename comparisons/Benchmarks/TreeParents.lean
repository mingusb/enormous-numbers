import TreeOrder
namespace TreeTape.Equivalence
open TreeExistence TreeTape.Ops Classical
open SetCoding (N)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

variable {t : T} {m : ℕ} {node : ℕ → Z}

def parent (t : T) (node : ℕ → Z) (x : ℕ) :=
  Nat.findGreatest (fun k => t.rel (node k) (node x)) (x-1)

theorem parents (a : Indexing t m node) : Parent t m node (parent t node) := by
  have low (x : ℕ) : parent t node x ≤ x-1 := Nat.findGreatest_le _
  have below (x : ℕ) (pos : 0<x) (hx : x<m) : t.rel (node (parent t node x)) (node x) := by
    have head : node 0 = t.rt := by
      obtain ⟨r,hr,e⟩ := a.all _ t.member
      have le := a.ord r hr 0 (by omega) (by rw [e];exact t.least _ (a.ent 0 (by omega)))
      have : r = 0 := by omega
      subst r;exact e
    have h : t.rel (node 0) (node x) := by rw [head];exact t.least _ (a.ent _ hx)
    unfold parent
    exact Nat.findGreatest_spec (P := fun k => t.rel (node k) (node x)) (Nat.zero_le (x-1)) h
  refine ⟨a,fun x pos _ => by have := low x;omega,below,?_⟩
  intro x hx k lt rel
  have l := low x
  have kp : k ≤ parent t node x := Nat.le_findGreatest (by omega : k ≤ x-1) rel
  have km : k<m := by omega
  have pm : parent t node x < m := by omega
  rcases t.chain _ (a.ent _ km) _ (a.ent _ pm) _ (a.ent _ hx) rel
      (below x (by omega) hx) with e|e
  · exact e
  · have pk := a.ord _ pm _ km e
    have eq := Nat.le_antisymm pk kp
    rw [eq]
    exact t.refl _ (a.ent _ km)

structure Packed (i : ℕ) where
  tree : T
  m : ℕ
  node : ℕ → Z
  p : Mem
  pos : 0 < m
  size : m ≤ i+1
  ok : Parent tree m node p
  proper : ∀ u, u<m → ¬ ((tree.col (node u)).1=true ∧ (tree.col (node u)).2=true)

def pack {d : Data} {i : ℕ} (h : d.Valid (N i)) : Packed i where
  tree := Data.make h
  m := (Data.make h).v.card
  node := Listing.name (Data.limited h)
  p := parent (Data.make h) (Listing.name (Data.limited h))
  pos := Finset.card_pos.mpr ⟨_,(Data.make h).member⟩
  size := Listing.size (Data.limited h)
  ok := parents (Listing.index (Data.limited h))
  proper := by
    intro u l
    have hv := (Listing.index (Data.limited h)).ent _ l
    have hc := (h.2 _ ((Data.vertex h).mp hv)).2.1
    intro e
    exact hc ⟨of_decide_eq_true e.1,of_decide_eq_true e.2⟩

#print axioms parents
#print axioms pack
end
end TreeTape.Equivalence
