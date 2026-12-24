import TreeDecode
namespace TreeTape.Equivalence
open TreeExistence TreeTape.Ops Classical
open SetCoding (N)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

namespace Listing
variable {t : T} {i : ℕ} {x y : Z}

def code (t : T) (i : ℕ) (x : Z) := (t.down x).card * (i+1) + value x
def earlier (t : T) (i : ℕ) (x : Z) := t.v.filter (fun y => code t i y < code t i x)
def rank (t : T) (i : ℕ) (x : Z) := (earlier t i x).card

theorem depth (hx : x ∈ t.v) (hy : y ∈ t.v) (a : t.rel x y) (e : x ≠ y) :
    (t.down x).card < (t.down y).card := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨zv,zx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨zv,t.trans z zv x hx y hy zx a⟩
  · intro sub
    have b : y ∈ t.down y := Finset.mem_filter.mpr ⟨hy,t.refl y hy⟩
    exact e (t.anti x hx y hy a (Finset.mem_filter.mp (sub b)).2)

theorem valueOK (h : t.Limited i) (hx : x ∈ t.v) : value x < i+1 ∧ N (value x) = x := by
  obtain ⟨k,rfl⟩ := h x hx
  rw [valueN]
  exact ⟨k.isLt,rfl⟩

theorem levelLt (h : t.Limited i) (hx : x ∈ t.v)
    (e : (t.down x).card < (t.down y).card) : code t i x < code t i y := by
  have a := (valueOK h hx).1
  have b := Nat.mul_le_mul_right (i+1) (Nat.succ_le_of_lt e)
  rw [Nat.succ_mul] at b
  unfold code
  omega

theorem codeInj (h : t.Limited i) (hx : x ∈ t.v) (hy : y ∈ t.v)
    (e : code t i x = code t i y) : x = y := by
  rcases lt_trichotomy (t.down x).card (t.down y).card with a|a|a
  · exact (ne_of_lt (levelLt h hx a) e).elim
  · unfold code at e
    rw [a] at e
    exact (valueOK h hx).2.symm.trans
      ((congrArg N (Nat.add_left_cancel e)).trans (valueOK h hy).2)
  · exact (ne_of_lt (levelLt h hy a) e.symm).elim

theorem rankLt (i : ℕ) (hx : x ∈ t.v) : rank t i x < t.v.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun s => lt_irrefl _ (Finset.mem_filter.mp (s hx)).2⟩

theorem rankStrict (hx : x ∈ t.v) (l : code t i x < code t i y) :
    rank t i x < rank t i y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨zv,zx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨zv,lt_trans zx l⟩
  · intro sub
    have b : x ∈ earlier t i y := Finset.mem_filter.mpr ⟨hx,l⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (sub b)).2

theorem rankInj (h : t.Limited i) : Set.InjOn (rank t i) ↑t.v := by
  intro x hx y hy eq
  rcases lt_trichotomy (code t i x) (code t i y) with a|a|a
  · exact (ne_of_lt (rankStrict hx a) eq).elim
  · exact codeInj h hx hy a
  · exact (ne_of_lt (rankStrict hy a) eq.symm).elim

theorem onto (h : t.Limited i) (u : ℕ) (hu : u<t.v.card) :
    ∃ x ∈ t.v, rank t i x = u := by
  have e : t.v.image (rank t i) = Finset.range t.v.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (rankLt i hx)
    · rw [Finset.card_range, Finset.card_image_iff.mpr (rankInj h)]
  exact Finset.mem_image.mp (e.symm ▸ Finset.mem_range.mpr hu : u ∈ t.v.image (rank t i))

def name (h : t.Limited i) (u : ℕ) := if l : u<t.v.card then choose (onto h u l) else t.rt

theorem spec (h : t.Limited i) (u : ℕ) (a : u<t.v.card) :
    name h u ∈ t.v ∧ rank t i (name h u) = u := by
  rw [name,dite_eq_left a]
  exact choose_spec (onto h u a)

theorem index (h : t.Limited i) : Indexing t t.v.card (name h) := by
  refine ⟨fun u a => (spec h u a).1,?_,?_⟩
  · intro w hw
    have l := rankLt i hw
    exact ⟨_,l,rankInj h (spec h _ l).1 hw (spec h _ l).2⟩
  · intro u hu v hv rel
    obtain ⟨a,b⟩ := spec h _ hu
    obtain ⟨c,d⟩ := spec h _ hv
    by_cases e : name h u = name h v
    · rw [e,d] at b;omega
    · have r := rankStrict a (levelLt h a (depth a c rel e))
      rw [b,d] at r
      exact Nat.le_of_lt r

theorem size (h : t.Limited i) : t.v.card ≤ i+1 := by
  have sub : t.v ⊆ (Finset.range (i+1)).image N := by
    intro x hx
    obtain ⟨k,rfl⟩ := h _ hx
    exact Finset.mem_image.mpr ⟨k.val,Finset.mem_range.mpr k.isLt,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
end Listing

#print axioms Listing.index
#print axioms Listing.size
end
end TreeTape.Equivalence
