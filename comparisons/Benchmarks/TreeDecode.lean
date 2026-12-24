import TreeEmbedding
namespace TreeTape.Equivalence
open TreeExistence TreeTape.Ops Classical
open SetCoding (N)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

inductive Anc (p : Mem) : ℕ → ℕ → Prop where
  | self (x) : Anc p x x
  | step {a x} (pos : 0<x) (s : Anc p a (up p x)) : Anc p a x

variable {p : Mem} {x y z : ℕ}
theorem Anc.le (a : Anc p x y) : x ≤ y := by
  induction a with
  | self => exact Nat.le_refl _
  | step pos _ ih => exact Nat.le_trans ih (Nat.le_of_lt (up_lt p pos))

theorem Anc.zero (p : Mem) (x : ℕ) : Anc p 0 x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases e : x=0
    · subst x;exact .self _
    · have pos : 0 < x := Nat.pos_of_ne_zero e
      exact .step pos (ih _ (up_lt p pos))

theorem Anc.trans (a : Anc p x y) (b : Anc p y z) : Anc p x z := by
  induction b with
  | self => exact a
  | step pos _ ih => exact .step pos ih

theorem Anc.linear (a : Anc p x z) (b : Anc p y z) : Anc p x y ∨ Anc p y x := by
  induction a with
  | self => exact Or.inr b
  | step pos prior ih =>
    cases b with
    | self => exact Or.inl (.step pos prior)
    | step _ prev => exact ih prev

def verts (m : ℕ) := (Finset.range m).image N
theorem onVerts {x : Z} {m : ℕ} (a : x ∈ verts m) : N (value x) = x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
  rw [valueN]

def decode (n : ℕ) (d : Mem) (i : ℕ) : T where
  v := verts (dim d i)
  rt := N 0
  col := fun x => tint (hue d i (value x))
  rel := fun x y => Anc (dad n d i) (value x) (value y)
  member := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),rfl⟩
  least := fun x _ => by rw [valueN];exact Anc.zero _ _
  refl := fun _ _ => Anc.self _
  anti := fun x a y b h k => (onVerts a).symm.trans
    ((congrArg N (Nat.le_antisymm h.le k.le)).trans (onVerts b))
  trans := fun _ _ _ _ _ _ h k => h.trans k
  chain := fun _ _ _ _ _ _ h k => h.linear k

variable {n i : ℕ} {d : Mem}
theorem decodedRel (n : ℕ) (d : Mem) (i u v : ℕ) :
    (decode n d i).rel (N u) (N v) ↔ Anc (dad n d i) u v := by
  simp [decode]
def representsDecoded (k : Legal n d) (hi : i<n) :
    Represents n d (loc n i) (decode n d (loc n i)) := by
  let u := loc n i
  let p := dad n d u
  have size : dim d u ≤ n := Nat.le_trans (Nat.succ_le_succ (k.size i hi)) hi
  have down : parentOK p (dim d u) := fun _ a b => k.parent i hi _ a (lt_of_lt_of_le b size)
  have parentEq (x : ℕ) (pos : 0<x) (hx : x<dim d u) : up p x = p x := by
    have := down _ pos hx
    unfold up;omega
  refine ⟨N,⟨⟨?_,?_,?_⟩,down,?_,?_⟩,?_,?_⟩
  · intro x hx
    exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr hx,rfl⟩
  · intro x hx
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hx
    exact ⟨v,Finset.mem_range.mp hv,e⟩
  · intro x _ y _ e
    exact ((decodedRel _ _ _ _ _).mp e).le
  · intro x a b
    apply (decodedRel _ _ _ _ _).mpr
    apply Anc.step a
    change Anc p (p x) (up p x)
    rw [parentEq x a b]
    exact .self _
  · intro x hx y l e
    apply (decodedRel _ _ _ _ _).mpr
    have e' : Anc p y x := (decodedRel _ _ _ _ _).mp e
    cases e' with
    | self => omega
    | step a b => rw [parentEq _ a hx] at b;exact b
  · intro x _
    simp [decode]
  · intro x hx
    exact k.color _ hi x (lt_of_lt_of_le hx size)

theorem successBound : ∃ b : ℕ, ∀ n, Successful n → n ≤ b := by
  obtain ⟨b,h⟩ := T.bound
  refine ⟨b,?_⟩
  rintro n ⟨d,fit,avoid⟩
  have k := permitted (format n) fit
  apply h n (fun i => decode n d (loc n i))
  constructor
  · intro i hi x hx
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hx
    have l : v < dim d (loc n i) := Finset.mem_range.mp hv
    exact ⟨⟨v,lt_of_lt_of_le l (Nat.succ_le_succ (k.size i hi))⟩,e.symm⟩
  · intro i hi j hj lt emb
    exact avoid i j lt hj ((mapIff (representsDecoded k hi) (representsDecoded k hj)).mpr emb)

#print axioms successBound
end
end TreeTape.Equivalence
