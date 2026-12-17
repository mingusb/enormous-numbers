import Init

/-! A maximal-family principle for families closed under unions of chains.
The proof builds the least collection closed under one chosen enlargement
and chain unions, and proves that the collection is itself a chain. -/
namespace TreeColors
open Classical
noncomputable section
namespace Maximal

abbrev Family (X : Type) := X → Prop

def Sub {X} (s t : Family X) := ∀ ⦃a⦄, s a → t a
def Chain {X} (C : Family (Family X)) :=
  ∀ ⦃s t⦄, C s → C t → Sub s t ∨ Sub t s
def union {X} (C : Family (Family X)) : Family X := fun a => ∃ s, C s ∧ s a

variable {X : Type} {s t u : Family X}

theorem refl (s : Family X) : Sub s s := fun _ => id
theorem trans (l : Sub s t) (r : Sub t u) : Sub s u := fun _ a => r (l a)
theorem antisym (l : Sub s t) (r : Sub t s) : s = t :=
  funext fun _ => propext ⟨fun a => l a,fun a => r a⟩
theorem into {C : Family (Family X)} (p : C s) : Sub s (union C) :=
  fun _ h => ⟨s,p,h⟩
theorem outside {C : Family (Family X)} (h : ∀ u, C u → Sub u s) :
    Sub (union C) s := fun _ ⟨u,p,a⟩ => h u p a

def Closed (f : Family X → Family X) (P : Family (Family X)) :=
  (∀ a, P a → P (f a)) ∧ (∀ C, Chain C → (∀ a, C a → P a) → P (union C))

def Core (f : Family X → Family X) (a : Family X) :=
  ∀ P, Closed f P → P a

variable {f : Family X → Family X}

theorem advance (h : Core f s) : Core f (f s) := fun P c => c.1 _ (h P c)
theorem combine {C : Family (Family X)} (c : Chain C) (h : ∀ a, C a → Core f a) :
    Core f (union C) := fun P p => p.2 C c (fun a u => h a u P p)

def Safe (f : Family X → Family X) (s : Family X) :=
  ∀ a, Core f a → ¬ Sub s a → Sub (f a) s

theorem separate (inc : ∀ a, Sub a (f a)) (h : Safe f s) (p : Core f t) :
    Sub t s ∨ Sub (f s) t := by
  let P := fun a => Core f a ∧ (Sub a s ∨ Sub (f s) a)
  have closed : Closed f P := by
    constructor
    · rintro a ⟨c,v|v⟩
      · refine ⟨advance c,?_⟩
        by_cases w : Sub s a
        · obtain rfl := antisym v w
          exact .inr (refl _)
        exact .inl (h a c w)
      exact ⟨advance c,.inr (trans v (inc _))⟩
    intro C c e
    refine ⟨combine c (fun a w => (e a w).1),?_⟩
    by_cases d : ∃ a, C a ∧ Sub (f s) a
    · obtain ⟨a,w,g⟩ := d
      exact .inr (trans g (into w))
    exact .inl (outside (fun a w => (e a w).2.resolve_right (fun g => d ⟨_,w,g⟩)))
  exact (p P closed).2

theorem safe (inc : ∀ a, Sub a (f a)) (h : Core f s) : Safe f s := by
  apply h (Safe f)
  constructor
  · intro a p b e l
    have bsub := (separate inc p e).resolve_right l
    by_cases w : Sub a b
    · obtain rfl := antisym bsub w
      exact refl _
    exact trans (p b e w) (inc _)
  intro C _ p a e d
  have g : ¬∀ s, C s → Sub s a := fun b => d (outside b)
  obtain ⟨s,q⟩ := Classical.not_forall.mp g
  have w : C s := Classical.byContradiction (fun d => q (fun v => False.elim (d v)))
  exact trans (p s w a e (fun j => q (fun _ => j))) (into w)

theorem maximal (P : Family (Family X))
    (closed : ∀ C, Chain C → (∀ a, C a → P a) → P (union C)) :
    ∃ s, P s ∧ ∀ t, P t → Sub s t → Sub t s := by
  let bigger := fun s t => P t ∧ Sub s t ∧ ¬ Sub t s
  let g := fun s => if h : ∃ t, bigger s t then choose h else s
  have inc (s) : Sub s (g s) := by
    unfold g
    split
    · rename_i h; exact (choose_spec h).2.1
    exact refl _
  have ok : Closed g P := by
    refine ⟨?_,closed⟩
    intro s p
    unfold g
    split
    · rename_i h; exact (choose_spec h).1
    exact p
  have chain : Chain (Core g) := by
    intro a b e h
    exact Or.symm ((separate inc (safe inc e) h).imp_right (fun l => trans (inc a) l))
  let z := union (Core g)
  have mem : Core g z := combine chain (fun _ c => c)
  have top : Sub (g z) z := into (advance mem)
  refine ⟨z,mem P ok,?_⟩
  intro t v e
  apply Classical.byContradiction
  intro no
  have l : ∃ u, bigger z u := ⟨t,v,e,no⟩
  unfold g at top
  rw [dite_eq_left l] at top
  exact (choose_spec l).2.2 top

end Maximal

end
end TreeColors
