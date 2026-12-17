import ColorSummit

/-! Edge colouring of finite bipartite multigraphs. Packet identities
distinguish parallel edges, even if their two ports coincide. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ports
variable {E V : Type} {L R : E → V} {s : List E} {k a b : Nat} {c : E → Nat}

def valid (L R : E → V) (s : List E) (k : Nat) (c : E → Nat) :=
  (∀ e ∈ s, c e < k) ∧
  ∀ e ∈ s, ∀ d ∈ s, c e = c d → (L e = L d ∨ R e = R d) → e = d

def free (L : E → V) (s : List E) (c : E → Nat) (x : V) (a : Nat) :=
  ∀ e ∈ s, L e = x → c e ≠ a

def atPort (L : E → V) (s : List E) (x : V) :=
  s.filter (fun e => decide (L e = x))

def bound (L : E → V) (s : List E) (k : Nat) :=
  ∀ x, (atPort L s x).length ≤ k

theorem inside {e x} : e ∈ atPort L s x ↔ e ∈ s ∧ L e=x := by
  simp [atPort]

theorem necessary (h : s.Nodup) (w : valid L R s k c) : bound L s k := by
  intro x
  have p : ((atPort L s x).map c).Nodup := by
    apply List.pairwise_map.mpr
    have d : (atPort L s x).Nodup := h.sublist (List.filter_sublist)
    apply d.imp_of_mem
    intro e d t u m q
    obtain ⟨te,ve⟩ := inside.mp t
    obtain ⟨td,vd⟩ := inside.mp u
    exact m (w.2 e te d td q (.inl (ve.trans vd.symm)))
  have sub : (atPort L s x).map c ⊆ List.range k := by
    intro i j
    obtain ⟨e,u,rfl⟩ := List.mem_map.mp j
    exact List.mem_range.mpr (w.1 e (inside.mp u).1)
  simpa using p.length_le_of_subset sub

theorem tail {e} (w : bound L (e::s) k) : bound L s k := by
  intro x
  have b := w x
  unfold atPort at *
  rw [List.filter_cons] at b
  split at b
  · rw [List.length_cons] at b;omega
  exact b

theorem vacant {e} (w : bound L (e::s) k) (c : E → Nat) :
    ∃ a, a < k ∧ free L s c (L e) a := by
  apply Classical.byContradiction
  intro h
  have sub : List.range k ⊆ (atPort L s (L e)).map c := by
    intro a q
    apply Classical.byContradiction
    intro r
    refine h ⟨a,List.mem_range.mp q,?_⟩
    intro d t l v
    exact r (List.mem_map.mpr ⟨d,inside.mpr ⟨t,l⟩,v⟩)
  have p := List.nodup_range.length_le_of_subset sub
  have b := w (L e)
  simp only [List.length_map,List.length_range,atPort,List.filter_cons,decide_true,
    ite_true,List.length_cons] at p b
  omega

inductive Mark (L R : E → V) (s : List E) (c : E → Nat) (a b : Nat) (x : V) :
    Sum V V → Prop where
  | start : Mark L R s c a b x (.inl x)
  | go {e} : e ∈ s → c e = b → Mark L R s c a b x (.inl (L e)) →
      Mark L R s c a b x (.inr (R e))
  | back {e} : e ∈ s → c e = a → Mark L R s c a b x (.inr (R e)) →
      Mark L R s c a b x (.inl (L e))

def switch (a b z : Nat) := if z=a then b else if z=b then a else z

theorem flip (a b z : Nat) : switch a b (switch a b z) = z := by
  unfold switch
  repeat' first | split | omega

def paint (L R : E → V) (s : List E) (c : E → Nat) (a b : Nat) (x : V)
    (u : Sum V V) (z : Nat) :=
  if Mark L R s c a b x u then switch a b z else z

variable {x y : V}

theorem sameEnds (w : valid L R s k c) (p : free L s c x a)
    {e} (i : e ∈ s) : paint L R s c a b x (.inl (L e)) (c e) =
      paint L R s c a b x (.inr (R e)) (c e) := by
  unfold paint
  by_cases u : c e = a
  · have t : Mark L R s c a b x (.inl (L e)) ↔ Mark L R s c a b x (.inr (R e)) := by
      constructor
      · intro m
        generalize h : Sum.inl (β:=V) (L e) = z at m
        cases m with
        | start => exact False.elim (p _ i (Sum.inl.inj h) u)
        | go => cases h
        | @back d j v r =>
          have l := w.2 _ i _ j (u.trans v.symm) (.inl (Sum.inl.inj h))
          exact l.symm ▸ r
      exact Mark.back i u
    simp only [t]
  by_cases z : c e = b
  · have t : Mark L R s c a b x (.inl (L e)) ↔ Mark L R s c a b x (.inr (R e)) := by
      refine ⟨Mark.go i z,?_⟩
      intro m
      generalize h : Sum.inr (α:=V) (R e) = t at m
      cases m with
      | @go d j v r =>
        have l := w.2 _ i _ j (z.trans v.symm) (.inr (Sum.inr.inj h))
        exact l.symm ▸ r
      | _ => cases h
    simp only [t]
  simp [switch,u,z]

def fresh (L R : E → V) (s : List E) (c : E → Nat) (a b : Nat) (x : V) (e : E) :=
  paint L R s c a b x (.inl (L e)) (c e)

theorem injectPaint {u v z} (h : paint L R s c a b x u v = paint L R s c a b x u z) :
    v = z := by
  unfold paint at h
  split at h
  · rw [← flip a b v,← flip a b z,h]
  exact h

theorem recolor (w : valid L R s k c) (p : free L s c x a) (q : free R s c y b)
    (i : a < k) (j : b < k) :
    let t := fresh L R s c a b x
    valid L R s k t ∧ free L s t x b ∧ free R s t y b := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro e u
    have l := w.1 e u
    simp only [fresh,paint,switch]
    repeat' first | split | omega
  · intro e u d v z h
    refine w.2 _ u _ v ?_ h
    unfold fresh at z
    rcases h with l|l
    · rw [l] at z
      exact injectPaint z
    rw [sameEnds w p u,sameEnds w p v,l] at z
    exact injectPaint z
  · intro e u z
    have t := p e u z
    unfold fresh paint
    rw [z,ite_eq_left Mark.start]
    unfold switch
    split <;> try split
    all_goals omega
  intro e u z
  have l : ¬Mark L R s c a b x (.inr y) := by
    intro h
    generalize w : Sum.inr (α:=V) y = v at h
    cases h with
    | go i t _ => exact q _ i (Sum.inr.inj w).symm t
    | _ => cases w
  unfold fresh
  rw [sameEnds w p u,z,paint,ite_eq_right l]
  exact q _ u z

theorem konig (h : s.Nodup) (l : bound L s k) (r : bound R s k) :
    ∃ c, valid L R s k c := by
  induction s with
  | nil => exact ⟨fun _ => 0,by simp [valid]⟩
  | cons e s ih =>
    obtain ⟨ne,ns⟩ := List.nodup_cons.mp h
    obtain ⟨c,v⟩ := ih ns (tail l) (tail r)
    obtain ⟨a,i,p⟩ := vacant l c
    obtain ⟨b,j,q⟩ := vacant r c
    let t := fresh L R s c a b (L e)
    obtain ⟨w,m,u⟩ := recolor v p q i j
    let y := fun d => if d=e then b else t d
    have z : y e=b := by simp [y]
    have same (d) (s' : d ∈ s) : y d = t d := by
      have h : d ≠ e := fun k => ne (k ▸ s')
      exact ite_eq_right h
    refine ⟨y,?_,?_⟩
    · intro d v'
      rcases List.mem_cons.mp v' with rfl|v'
      · rwa [z]
      rw [same _ v']
      exact w.1 _ v'
    intro i hi j hj a g
    rcases List.mem_cons.mp hi with he|he <;>
      rcases List.mem_cons.mp hj with hf|hf
    · exact he.trans hf.symm
    · subst i
      rw [z,same _ hf] at a
      rcases g with d|d
      · exact False.elim (m _ hf d.symm a.symm)
      exact False.elim (u _ hf d.symm a.symm)
    · subst j
      rw [z,same _ he] at a
      rcases g with d|d
      · exact False.elim (m _ he d a)
      exact False.elim (u _ he d a)
    rw [same _ he,same _ hf] at a
    exact w.2 _ he _ hf a g

end Ports

end
end TreeColors
