import TreeParents
namespace TreeTape.Equivalence
open TreeExistence TreeTape.Ops Classical
open SetCoding (N)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

variable {n i : ℕ}
abbrev Records (n : ℕ) := ∀ i, i<n → Packed i

def slot (r : Records n) (i t : ℕ) : ℕ :=
  if h : i<n then
    let a := r i h
    if t=0 then a.m-1 else if t ≤ n then shade (a.tree.col (a.node (t-1)))
    else if 0<t-n-1 ∧ t-n-1 < a.m then a.p (t-n-1) else 0
  else 0

def write (r : Records n) (k : ℕ) := slot r ((k-n)/width n) ((k-n)%width n)

theorem slotValid (r : Records n) (i t : ℕ) : slot r i t ≤ capAt n i t := by
  unfold slot capAt
  split
  · next h =>
    dsimp only
    by_cases e : t=0
    · rw [ite_eq_left e,ite_eq_left e]
      have := (r i h).size
      omega
    rw [ite_eq_right e,ite_eq_right e]
    by_cases b : t ≤ n
    · rw [ite_eq_left b,ite_eq_left b];exact shade_ok _
    rw [ite_eq_right b,ite_eq_right b]
    split
    · next l =>
      have := (r i h).ok.lower _ l.1 l.2
      omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem entered (r : Records n) : Fits (layout n) (write r) n (limit n) :=
  fun _ _ _ => slotValid r _ _

theorem writeAt (r : Records n) {t : ℕ} (h : t < width n) :
    write r (loc n i + t) = slot r i t := by
  have e : loc n i + t - n = t + i*width n := by unfold loc;omega
  rw [write,e,Nat.add_mul_div_right _ _ (by unfold width;omega),Nat.div_eq_of_lt h,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

theorem writeDim (r : Records n) (hi : i<n) : dim (write r) (loc n i) = (r i hi).m := by
  have e := writeAt (i:=i) (t:=0) r (by unfold width;omega)
  simp only [Nat.add_zero,slot,dite_eq_left hi,ite_true] at e
  have := (r i hi).pos
  unfold dim;omega

theorem writeColor (r : Records n) (hi : i<n) {u : ℕ} (hu : u<(r i hi).m) :
    hue (write r) (loc n i) u = shade ((r i hi).tree.col ((r i hi).node u)) := by
  have := (r i hi).size
  rw [hue,Nat.add_assoc,writeAt r (by unfold width;omega),slot,dite_eq_left hi]
  dsimp only
  rw [ite_eq_right (by omega : u+1≠0),ite_eq_left (by omega : u+1 ≤ n),Nat.add_sub_cancel]

theorem writeParent (r : Records n) (hi : i<n) {u : ℕ} (pos : 0<u) (hu : u<(r i hi).m) :
    dad n (write r) (loc n i) u = (r i hi).p u := by
  have := (r i hi).size
  rw [dad,Nat.add_assoc,Nat.add_assoc,writeAt r (by unfold width;omega),slot,dite_eq_left hi]
  dsimp only
  rw [ite_eq_right (by omega : n+(u+1)≠0),ite_eq_right (by omega : ¬ n+(u+1) ≤ n),
    show n+(u+1)-n-1=u by omega,ite_eq_left (And.intro pos hu)]

def rep (r : Records n) (hi : i<n) :
    Represents n (write r) (loc n i) (r i hi).tree := by
  refine ⟨(r i hi).node,?_,?_,?_⟩
  · rw [writeDim r hi]
    refine ⟨(r i hi).ok.toIndexing,?_,?_,?_⟩
    · intro u a b
      rw [writeParent r hi a b]
      exact (r i hi).ok.lower _ a b
    · intro u a b
      rw [writeParent r hi a b]
      exact (r i hi).ok.below _ a b
    · intro u hu v l h
      rw [writeParent r hi (by omega) hu]
      exact (r i hi).ok.highest _ hu _ l h
  · rw [writeDim r hi]
    intro k hk
    rw [writeColor r hi hk,tint_shade _ ((r i hi).proper _ hk)]
  · rw [writeDim r hi]
    intro k hk
    rw [writeColor r hi hk];exact shade_ok _

#print axioms rep
#print axioms entered
end
end TreeTape.Equivalence
