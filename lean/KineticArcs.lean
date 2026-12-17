import KineticWaiting

/-! Replace the changing vertex type in an iterated line graph by
a fixed tree type, with an exact validity predicate at each stage. -/
namespace TreeColors.FlatArc
open Classical Shifts
noncomputable section

inductive Vertex where
  | point (i : Nat)
  | arc (x y : Vertex)
open Vertex

def link (x y : Vertex) :=
  (∃ i j, x = point i ∧ y = point j ∧ i < j) ∨
  ∃ a b c, x = arc a b ∧ y = arc b c

def valid (N : Nat) : Nat → Vertex → Prop
  | 0,x => ∃ i, x = point i ∧ i < N
  | r+1,x => ∃ a b, x = arc a b ∧ valid N r a ∧ valid N r b ∧ link a b

def colorable (r m N : Nat) :=
  ∃ f : Vertex → Nat, (∀ x, valid N r x → f x < m) ∧
    ∀ x y, valid N r x → valid N r y → link x y → f x ≠ f y

structure Copy (N r : Nat) (G : Graph) where
  put : G.V → Vertex
  validAt : ∀ x, valid N r (put x)
  cover : ∀ a, valid N r a → ∃ x, put x = a
  unique : ∀ x y, put x = put y → x = y
  adj : ∀ x y, G.edge x y ↔ link (put x) (put y)

def first (N) : Copy N 0 (chain N) where
  put i := point i.val
  validAt i := ⟨_,rfl,i.isLt⟩
  cover := by
    rintro _ ⟨i,rfl,h⟩
    exact ⟨⟨i,h⟩,rfl⟩
  unique _ _ h := Fin.ext (point.inj h)
  adj i j := by
    constructor
    · exact fun h => Or.inl ⟨_,_,rfl,rfl,h⟩
    rintro (⟨a,b,p,q,h⟩ | ⟨a,b,c,p,_⟩)
    · cases p;cases q;exact h
    contradiction

def next {N r G} (v : Copy N r G) : Copy N (r+1) (line G) where
  put x := arc (v.put x.val.1) (v.put x.val.2)
  validAt x := ⟨_,_,rfl,v.validAt _,v.validAt _,(v.adj ..).mp x.property⟩
  cover := by
    rintro _ ⟨a,b,rfl,p,q,t⟩
    obtain ⟨x,rfl⟩ := v.cover _ p
    obtain ⟨y,rfl⟩ := v.cover _ q
    exact ⟨⟨(x,y),(v.adj ..).mpr t⟩,rfl⟩
  unique x y h := by
    obtain ⟨a,b⟩ := arc.inj h
    exact Subtype.ext (Prod.ext (v.unique _ _ a) (v.unique _ _ b))
  adj x y := by
    change x.val.2 = y.val.1 ↔ _
    constructor
    · intro h
      exact Or.inr ⟨_,_,_,rfl,congrArg (fun t => arc t _) (congrArg v.put h.symm)⟩
    rintro (⟨_,_,p,_⟩ | ⟨_,_,_,p,q⟩)
    · contradiction
    exact v.unique _ _ ((arc.inj p).2.trans (arc.inj q).1.symm)

theorem available (N r : Nat) :
    Nonempty (Copy N r (iterate Shifts.line r (chain N))) := by
  induction r with
  | zero => exact ⟨first N⟩
  | succ r ih =>
    rw [Shifts.out]
    exact ⟨next (Classical.choice ih)⟩

theorem same (r m N : Nat) : colorable r m N ↔ possible r m N := by
  let h := Classical.choice (available N r)
  constructor
  · rintro ⟨f,b,t⟩
    exact ⟨fun i => ⟨f (h.put i),b _ (h.validAt i)⟩,fun i j w e =>
      t _ _ (h.validAt i) (h.validAt j) ((h.adj ..).mp w) (congrArg Fin.val e)⟩
  rintro ⟨g,c⟩
  let f := fun a => if p : valid N r a then (g (choose (h.cover a p))).val else 0
  have e (x) : f (h.put x) = (g x).val := by
    unfold f
    rw [dite_eq_left (h.validAt x),h.unique _ _ (choose_spec (h.cover _ (h.validAt x)))]
  refine ⟨f,?_,?_⟩
  · intro a p
    obtain ⟨x,rfl⟩ := h.cover a p
    rw [e];exact (g x).isLt
  intro a b p q t k
  obtain ⟨x,rfl⟩ := h.cover a p
  obtain ⟨y,rfl⟩ := h.cover b q
  rw [e,e] at k
  exact c x y ((h.adj ..).mpr t) (Fin.ext k)

end
end TreeColors.FlatArc
