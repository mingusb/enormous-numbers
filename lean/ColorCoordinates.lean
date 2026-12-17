import ColorCanonical

namespace TreeColors
open Classical
noncomputable section
namespace KeySet
open Ramsey

/-- Insert one gap, either just before coordinate i or just after it. -/
def skip (a : Nat) : Rate := fun j => if j < a then j else j+1
def Essential (D : Rate → Nat) (i : Nat) := D (skip (i+1)) ≠ D (skip i)
def Local (r : Nat) (D : Rate → Nat) := ∀ x y, Agree r x y → D x = D y

theorem place {r i : Nat} {x y : Rate} (a : Increases x) (b : Increases y)
    (e : ∀ j, j < r → j ≠ i → x j = y j) (l : x i < y i) :
    ∃ g, Increases g ∧ Agree r (g ∘ skip (i+1)) x ∧ Agree r (g ∘ skip i) y := by
  let g := fun k => if k ≤ i then x k else y (k-1)
  have t : Increases g := by
    apply increasesOfStep
    intro j
    by_cases w : j < i
    · simp only [g,ite_eq_left (by omega : j ≤ i),ite_eq_left (by omega : j+1 ≤ i)]
      exact a (Nat.lt_succ_self _)
    by_cases u : j = i
    · subst j;simpa [g,show ¬i+1 ≤ i by omega] using l
    simp only [g,ite_eq_right (by omega : ¬j ≤ i),ite_eq_right (by omega : ¬j+1 ≤ i)]
    exact b (by omega)
  refine ⟨g,t,?_,?_⟩
  · intro j p
    by_cases w : j < i+1
    · simp [skip,w,g,show j ≤ i by omega]
    simp [skip,w,g,show ¬j+1 ≤ i by omega,e j p (by omega)]
  intro j p
  by_cases w : j < i
  · simp [skip,w,g,show j ≤ i by omega,e j p (by omega)]
  simp [skip,w,g,show ¬j+1 ≤ i by omega]

theorem oneChange {D : Rate → Nat} {r i x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (e : ∀ j, j < r → j ≠ i → x j = y j)
    (l : x i < y i) : D x = D y ↔ ¬Essential D i := by
  obtain ⟨g,t,p,h⟩ := place a b e l
  rw [← q _ _ p,← q _ _ h,d _ _ _ t]
  simp [Essential]

theorem flexible {D : Rate → Nat} {r i x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (e : ∀ j, j < r → j ≠ i → x j = y j)
    (u : ¬Essential D i) : D x = D y := by
  rcases Nat.lt_trichotomy (x i) (y i) with l|l|l
  · exact (oneChange d q a b e l).mpr u
  · apply q;intro j t
    by_cases h : j = i
    · rw [h];exact l
    exact e _ t h
  exact ((oneChange d q b a (fun j t ne => (e j t ne).symm) l).mpr u).symm

def stretch (c : Nat) (v : Nat) (i : Nat) := if i = v then 2*i+c else 2*i

theorem rises {c v} (l : c ≤ 1) : Increases (stretch c v) := by
  intro i j h
  simp only [stretch]
  split <;> split <;> omega

/-- If an essential entry moved upwards, its old value must occur at
an earlier essential index on the other side. Iterating is impossible. -/
theorem forced {D : Rate → Nat} {r x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (h : D x = D y) (i : Nat)
    (l : i < r) (p : Essential D i) : y i ≤ x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Nat.le_of_not_lt
    intro u
    let f := stretch 0 (x i)
    let g := stretch 1 (x i)
    have s : Increases f := rises (by decide)
    have t : Increases g := rises (by decide)
    have off (v : Nat) (m : v ≠ x i) : f v = g v := by simp [f,g,stretch,m]
    have same : D (f ∘ y) = D (g ∘ y) := by
      by_cases e : ∃ j < r, y j = x i
      · obtain ⟨j,e,z⟩ := e
        have w : j < i := reflect b (z ▸ u)
        apply flexible (i:=j) d q (compose s b) (compose t b)
        · intro k _ ne
          apply off
          intro r
          have v := r.trans z.symm
          rcases Nat.lt_trichotomy k j with g|g|g
          · exact Nat.ne_of_lt (b g) v
          · exact ne g
          exact Nat.ne_of_lt (b g) v.symm
        intro m
        have c := ih j w e m
        have v := a w
        omega
      exact q _ _ (fun j r => off _ (fun z => e ⟨j,r,z⟩))
    have eq : D (f ∘ x) = D (g ∘ x) :=
      ((d x y f s).mpr h).trans (same.trans ((d x y g t).mpr h).symm)
    have step : (f ∘ x) i < (g ∘ x) i := by simp [f,g,stretch]
    have z : ∀ j, j < r → j ≠ i → (f ∘ x) j = (g ∘ x) j := by
      intro j _ r
      apply off
      rcases Nat.lt_trichotomy j i with v|v|v
      · exact Nat.ne_of_lt (a v)
      · exact False.elim (r v)
      exact Ne.symm (Nat.ne_of_lt (a v))
    exact ((oneChange d q (compose s a) (compose t a) z step).mp eq) p

/-- Replace entries from left to right by smaller target entries. -/
theorem reduce {D : Rate → Nat} {r x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) (m : ∀ i, y i ≤ x i)
    (h : ∀ i, i < r → Essential D i → x i = y i) : D x = D y := by
  let z := fun k i => if i < k then y i else x i
  have inc (k) : Increases (z k) := by
    intro i j l
    unfold z
    split <;> split
    · exact b l
    · exact Nat.lt_of_le_of_lt (m i) (a l)
    · omega
    exact a l
  have u (k) (e : k ≤ r) : D x = D (z k) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [ih (by omega)]
      have same (j) (_ : j < r) (t : j ≠ k) : z k j = z (k+1) j := by
        unfold z;split <;> split <;> first | rfl | omega
      by_cases w : Essential D k
      · apply q
        intro j p
        by_cases l : j = k
        · subst j;simp [z,h k (by omega) w]
        exact same j p l
      exact flexible d q (inc k) (inc (k+1)) same w
  exact (u r (Nat.le_refl _)).trans (q _ _ (fun i l => ite_eq_left l))

theorem criterion {D : Rate → Nat} {r x y} (d : Stable D) (q : Local r D)
    (a : Increases x) (b : Increases y) :
    D x = D y ↔ ∀ i, i < r → Essential D i → x i = y i := by
  constructor
  · exact fun h i l p => Nat.le_antisymm (forced d q b a h.symm i l p) (forced d q a b h i l p)
  intro h
  let z := fun j => min (x j) (y j)
  have u : Increases z := by
    intro i j l
    have r := a l
    have t := b l
    unfold z;omega
  have e : D x = D z := reduce d q a u (fun _ => Nat.min_le_left ..)
    (fun i l p => by simp [z,h i l p])
  exact e.trans (reduce d q b u (fun _ => Nat.min_le_right ..)
    (fun i l p => by simp [z,h i l p])).symm

theorem sameChunk {r x y} (h : Agree r x y) : chunk r x = chunk r y := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    rw [chunk,chunk,h 0 (Nat.succ_pos _)]
    exact congrArg _ (ih (fun i e => h (i+1) (Nat.succ_lt_succ e)))

theorem erdosRado (r : Nat) (C : Paint) :
    ∃ f, Increases f ∧ ∃ I, ∀ x y, Increases x → Increases y → Rule r C f I x y := by
  obtain ⟨f,p,h⟩ := thin r C
  let D := fun x => Label r C (f ∘ x)
  have q : Local r D := by
    intro x y h
    unfold D Label
    rw [← mapChunk,← mapChunk,sameChunk h]
  exact ⟨f,p,Essential D,fun _ _ a b => criterion h q a b⟩

end KeySet

end
end TreeColors
