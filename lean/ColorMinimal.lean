import ColorCompact

/-! Infinite increasing subsequences, minimal bad sequences, and their
proper subobjects. These lemmas also work for non-transitive relations. -/
namespace TreeColors
open Classical
noncomputable section

def Bad {A : Type} (R : A → A → Prop) (x : Nat → A) :=
  ∀ i j, i < j → ¬R (x i) (x j)

theorem inevitableOf {A : Type} {R : A → A → Prop}
    (h : ∀ x, Bad R x → False) : Inevitable R := by
  intro x
  apply Classical.byContradiction
  exact fun no => h x (fun i j a b => no ⟨i,j,a,b⟩)

def CofinalSet (S : Nat → Prop) := ∀ k, ∃ i ≥ k, S i

def after (R : Nat → Nat → Prop) (S : Nat → Prop) (i j : Nat) :=
  S j ∧ i < j ∧ R i j

theorem pivot {R : Nat → Nat → Prop} (h : Inevitable R)
    {S : Nat → Prop} (s : CofinalSet S) :
    ∃ i, S i ∧ CofinalSet (after R S i) := by
  apply Classical.byContradiction
  intro no
  have step (i : Subtype S) : ∃ j : Subtype S, i.val < j.val ∧
      ∀ k : Subtype S, j.val ≤ k.val → ¬R i.val k.val := by
    have d : ¬CofinalSet (after R S i.val) := fun v => no ⟨_,i.property,v⟩
    obtain ⟨u,p⟩ := Classical.not_forall.mp d
    obtain ⟨j,l,b⟩ := s (u+i.val+1)
    exact ⟨⟨j,b⟩,show i.val < j by omega,
      fun k r e => p ⟨k.val,by change j ≤ k.val at r; omega,k.property,
        by change j ≤ k.val at r; omega,e⟩⟩
  obtain ⟨t,_,v⟩ := s 0
  let f : Nat → Subtype S := Nat.rec ⟨t,v⟩ (fun _ i => choose (step i))
  have inc : Increases (fun i => (f i).val) :=
    increasesOfStep (fun i => (choose_spec (step (f i))).1)
  obtain ⟨i,j,w,p⟩ := h (fun i => (f i).val)
  have w' : (f (i+1)).val ≤ (f j).val := by
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ j by omega) with e|e
    · rw [e]; exact Nat.le_refl _
    exact Nat.le_of_lt (inc e)
  exact (choose_spec (step (f i))).2 (f j) w' p

theorem goodPart {A : Type} {R : A → A → Prop} (h : Inevitable R)
    (x : Nat → A) : ∃ f, Increases f ∧ ∀ ⦃i j⦄, i < j → R (x (f i)) (x (f j)) := by
  let Q := fun i j => R (x i) (x j)
  have hh : Inevitable Q := fun g => h (fun i => x (g i))
  let sel := fun t : Subtype CofinalSet => choose (pivot hh t.property)
  let next := fun t : Subtype CofinalSet =>
    (⟨after Q t.val (sel t),(choose_spec (pivot hh t.property)).2⟩ : Subtype CofinalSet)
  let z : Nat → Subtype CofinalSet :=
    Nat.rec ⟨fun _ => True,fun k => ⟨k,Nat.le_refl _,trivial⟩⟩ (fun _ s => next s)
  let f := fun i => sel (z i)
  have down (j k a : Nat) (l : k ≤ j) : (z j).val a → (z k).val a := by
    induction l with
    | refl => exact id
    | step _ ih => exact fun p => ih p.1
  have stay (j k : Nat) (l : k ≤ j) : after Q (z k).val (f k) (f (j+1)) :=
    down (j+1) (k+1) _ (Nat.succ_le_succ l) (choose_spec (pivot hh (z (j+1)).property)).1
  have later (i j) (l : i < j) : after Q (z i).val (f i) (f j) := by
    cases j with
    | zero => omega
    | succ j => exact stay j i (by omega)
  exact ⟨f,fun i j l => (later i j l).2.1,fun i j l => (later i j l).2.2⟩

def MinimalBad {A : Type} (R : A → A → Prop) (size : A → Nat) (x : Nat → A) :=
  Bad R x ∧ ∀ k y, Bad R y → Agree k y x → size (x k) ≤ size (y k)

theorem shortestBad {A : Type} {R : A → A → Prop} (size : A → Nat) {x}
    (b : Bad R x) : ∃ y, MinimalBad R size y := by
  let B := {y // Bad R y}
  have step (k : Nat) (t : B) : ∃ u : B, Agree k u.val t.val ∧
      ∀ v : B, Agree k v.val t.val → size (u.val k) ≤ size (v.val k) := by
    let P := fun m => ∃ u : B, Agree k u.val t.val ∧ size (u.val k) = m
    obtain ⟨_,⟨u,h,rfl⟩,s⟩ := naturalsLeast P ⟨_,t,fun _ _ => rfl,rfl⟩
    exact ⟨u,h,fun v e => s _ ⟨v,e,rfl⟩⟩
  let z : Nat → B := Nat.rec ⟨x,b⟩ (fun k t => choose (step k t))
  let f := fun i => (z (i+1)).val i
  have e (i k : Nat) (l : i < k) : (z k).val i = f i := by
    change i+1 ≤ k at l
    induction l with
    | refl => rfl
    | @step k l ih => exact ((choose_spec (step k (z k))).1 i l).trans ih
  refine ⟨f,?_,?_⟩
  · intro i j l p
    rw [← e i (j+1) (by omega),← e j (j+1) (by omega)] at p
    exact (z (j+1)).property i j l p
  intro k y h a
  exact (choose_spec (step k (z k))).2 ⟨y,h⟩ (fun i l => (a i l).trans (e i k l).symm)

theorem inevitableMinimal {A : Type} {R : A → A → Prop} (size : A → Nat)
    (p : ∀ x, MinimalBad R size x → False) : Inevitable R := by
  apply inevitableOf
  intro x h
  obtain ⟨y,m⟩ := shortestBad size h
  exact p y m

def Under {A : Type} (sub : A → A → Prop) (x : Nat → A) :=
  {a // ∃ i, sub a (x i)}

/-- The collection of all proper children in a minimal bad sequence
cannot itself admit a bad sequence. Splice such a sequence into the
original one at the first parent, contradicting minimality there. -/
theorem childrenGood {A : Type} {R sub : A → A → Prop} {size : A → Nat} {x}
    (b : MinimalBad R size x)
    (shrinks : ∀ {a c}, sub a c → size a < size c)
    (liftR : ∀ {a c d}, R a c → sub c d → R a d) :
    Inevitable (fun a c : Under sub x => R a.val c.val) := by
  apply inevitableOf
  intro y bad
  let p := fun i => choose (y i).property
  have child (i : Nat) : sub (y i).val (x (p i)) := choose_spec (y i).property
  obtain ⟨f,inc,mono⟩ := risingPart p
  let k := p (f 0)
  let z := fun i => if i < k then x i else (y (f (i-k))).val
  have old : Agree k z x := fun _ l => ite_eq_left l
  have ab : Bad R z := by
    intro i j l e
    by_cases hj : j < k
    · rw [old i (by omega),old j hj] at e
      exact b.1 i j l e
    have right : z j = (y (f (j-k))).val := ite_eq_right hj
    rw [right] at e
    by_cases hi : i < k
    · rw [old i hi] at e
      have u : k ≤ p (f (j-k)) := by
        rcases Nat.eq_zero_or_pos (j-k) with eq|pos
        · rw [eq]; exact Nat.le_refl _
        exact mono pos
      exact b.1 i _ (Nat.lt_of_lt_of_le hi u) (liftR e (child _))
    have left : z i = (y (f (i-k))).val := ite_eq_right hi
    rw [left] at e
    exact bad _ _ (inc (show i-k < j-k by omega)) e
  have low := b.2 k z ab old
  have eq : z k = (y (f 0)).val := by simp [z]
  rw [eq] at low
  exact Nat.not_le_of_lt (shrinks (child _)) low

end
end TreeColors
