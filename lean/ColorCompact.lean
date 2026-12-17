import ColorTypes

/-! Uniform bounds for finite searches, and compactness of a tree with
a finite menu at each position. No computability assumption on the menus. -/
namespace TreeColors
open Classical
noncomputable section

def Peak (P : Nat → Prop) (n : Nat) := P n ∧ ∀ m, P m → m ≤ n

/-- The maximum, with zero as fallback when no maximum exists. -/
def peak (P : Nat → Prop) : Nat :=
  if h : ∃ n, Peak P n then choose h else 0

theorem hasPeak {P : Nat → Prop} {b : Nat} (f : ∀ n, P n → n ≤ b)
    (e : ∃ n, P n) : Peak P (peak P) := by
  have h : ∃ n, Peak P n := by
    induction b with
    | zero =>
      obtain ⟨n,q⟩ := e
      exact ⟨n,q,fun m p => Nat.le_trans (f m p) (Nat.zero_le n)⟩
    | succ b ih =>
      by_cases q : P (b+1)
      · exact ⟨_,q,f⟩
      apply ih
      intro n p
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (f n p) (fun u => q (Eq.mp (congrArg P u) p)))
  unfold peak
  rw [dite_eq_left h]
  exact choose_spec h

theorem selectOften {A : Type} (l : List A) (P : A → Nat → Prop)
    (h : ∀ k, ∃ a ∈ l, ∃ n ≥ k, P a n) :
    ∃ a ∈ l, ∀ k, ∃ n ≥ k, P a n := by
  induction l with
  | nil => obtain ⟨_,m,_⟩ := h 0; cases m
  | cons a l ih =>
    by_cases ha : ∀ k, ∃ n ≥ k, P a n
    · exact ⟨a,List.mem_cons_self,ha⟩
    obtain ⟨k,hk⟩ := Classical.not_forall.mp ha
    have rem (j : Nat) : ∃ x ∈ l, ∃ n ≥ j, P x n := by
      obtain ⟨x,hx,n,hn,p⟩ := h (k+j)
      refine ⟨x,?_,n,by omega,p⟩
      apply (List.mem_cons.mp hx).resolve_left
      rintro rfl
      exact hk ⟨n,by omega,p⟩
    obtain ⟨x,hx,p⟩ := ih rem
    exact ⟨x,List.mem_cons_of_mem _ hx,p⟩

def Agree {A : Type} (k : Nat) (x y : Nat → A) := ∀ i, i < k → x i = y i

/-- A legal prefix is determined by its first k terms. -/
structure Menus {A : Type} (P : Nat → (Nat → A) → Prop) : Prop where
  cut : ∀ {k m x y}, k ≤ m → Agree k x y → P m x → P k y
  menu : ∀ i, ∃ xs : List A, ∀ {m x}, i < m → P m x → x i ∈ xs

def Viable {A : Type} (P : Nat → (Nat → A) → Prop) (k : Nat) (x : Nat → A) :=
  ∀ j, ∃ m ≥ j, ∃ y, P m y ∧ Agree k y x

theorem extendViable {A : Type} {P : Nat → (Nat → A) → Prop} (r : Menus P)
    {k : Nat} (x : Subtype (Viable P k)) :
    ∃ y : Subtype (Viable P (k+1)), Agree k y.val x.val := by
  obtain ⟨xs,hxs⟩ := r.menu k
  let ok := fun a m => ∃ y, P m y ∧ Agree k y x.val ∧ y k = a
  have many (j : Nat) : ∃ a ∈ xs, ∃ m ≥ j, ok a m := by
    obtain ⟨m,hm,y,p,e⟩ := x.property (j+k+1)
    exact ⟨_,hxs (by omega : k < m) p,m,by omega,y,p,e,rfl⟩
  obtain ⟨a,_,ha⟩ := selectOften xs ok many
  let z := fun i => if i = k then a else x.val i
  have old : Agree k z x.val := fun i hi => ite_eq_right (Nat.ne_of_lt hi)
  refine ⟨⟨z,?_⟩,old⟩
  intro j
  obtain ⟨m,hm,y,p,e,w⟩ := ha j
  refine ⟨m,hm,y,p,?_⟩
  intro i hi
  by_cases h : i = k
  · subst i; exact w.trans (ite_eq_left rfl).symm
  exact (e i (by omega)).trans (old i (by omega)).symm

/-- Arbitrarily long legal prefixes yield a single infinite play. -/
theorem compactPlay {A : Type} {P : Nat → (Nat → A) → Prop} (r : Menus P)
    (h : ∀ j, ∃ m ≥ j, ∃ y, P m y) : ∃ f, ∀ k, P k f := by
  obtain ⟨_,_,x,_⟩ := h 0
  have v : Viable P 0 x := by
    intro j
    obtain ⟨m,hm,y,p⟩ := h j
    exact ⟨m,hm,y,p,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  let z : (i : Nat) → Subtype (Viable P i) :=
    Nat.rec ⟨x,v⟩ (fun _ t => choose (extendViable r t))
  have step (i : Nat) : Agree i (z (i+1)).val (z i).val :=
    choose_spec (extendViable r (z i))
  let f := fun i => (z (i+1)).val i
  have keep (i k : Nat) (e : i < k) : (z k).val i = f i := by
    change i+1 ≤ k at e
    induction e with
    | refl => rfl
    | step l ih => exact (step _ i l).trans ih
  refine ⟨f,fun k => ?_⟩
  obtain ⟨m,hm,y,p,e⟩ := (z k).property k
  exact r.cut hm (fun i hi => (e i hi).trans (keep i k hi)) p

theorem finitePlay {A : Type} {P : Nat → (Nat → A) → Prop} (r : Menus P)
    (z : ∃ x, P 0 x) (h : ∀ f, (∀ k, P k f) → False) :
    Peak (fun k => ∃ f, P k f) (peak fun k => ∃ f, P k f) := by
  have d : ¬∀ j, ∃ m ≥ j, ∃ y, P m y := by
    intro u
    obtain ⟨f,p⟩ := compactPlay r u
    exact h f p
  obtain ⟨j,hj⟩ := Classical.not_forall.mp d
  exact hasPeak (b := j) (fun m p => Nat.le_of_not_ge (fun ge => hj ⟨m,ge,p⟩)) ⟨0,z⟩

/-- A relation has no infinite bad sequence. -/
def Inevitable {A : Type} (R : A → A → Prop) :=
  ∀ x : Nat → A, ∃ i j, i < j ∧ R (x i) (x j)

/-- The objects are small at their time of appearance. No earlier
object can be embedded into any later one. -/
def Avoid {A : Type} (R : A → A → Prop) (S : Nat → A → Prop)
    (k : Nat) (x : Nat → A) :=
  (∀ i, i < k → S i (x i)) ∧ ∀ i j, i < j → j < k → ¬ R (x i) (x j)

def record {A : Type} (R : A → A → Prop) (S : Nat → A → Prop) :=
  peak (fun k => ∃ x, Avoid R S k x)

def Limited {A : Type} (S : Nat → A → Prop) :=
  ∀ i, ∃ xs : List A, ∀ a, S i a → a ∈ xs

theorem recordExact {A : Type} [Inhabited A] {R : A → A → Prop} {S : Nat → A → Prop}
    (r : Inevitable R) (s : Limited S) :
    Peak (fun k => ∃ x, Avoid R S k x) (record R S) := by
  refine finitePlay ⟨?_,?_⟩ ⟨default,fun _ h => by omega,fun _ _ _ h => by omega⟩ ?_
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    intro i j a b
    rw [← e i (by omega),← e j b]
    exact p.2 i j a (by omega)
  · intro i
    obtain ⟨xs,h⟩ := s i
    exact ⟨xs,fun l p => h _ (p.1 i l)⟩
  intro f h
  obtain ⟨i,j,a,b⟩ := r f
  exact (h (j+1)).2 i j a (Nat.lt_succ_self _) b

theorem naturalsLeast (P : Nat → Prop) (h : ∃ j, P j) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨j,p⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases q : ∃ k, k < j ∧ P k
    · obtain ⟨k,l,u⟩ := q
      exact ih k l u
    exact ⟨j,p,fun k u => Nat.le_of_not_lt (fun l => q ⟨k,l,u⟩)⟩

def Increases (f : Rate) := ∀ ⦃i j⦄, i < j → f i < f j

theorem increasesOfStep {f : Rate} (h : ∀ i, f i < f (i+1)) : Increases f := by
  intro i j l
  induction l with
  | refl => exact h i
  | step _ ih => exact Nat.lt_trans ih (h _)

/-- Successively visit a minimum of the remaining tail. -/
theorem risingPart (a : Rate) :
    ∃ f, Increases f ∧ ∀ ⦃i j⦄, i < j → a (f i) ≤ a (f j) := by
  have step (k : Nat) : ∃ i, k ≤ i ∧ ∀ j, k ≤ j → a i ≤ a j := by
    obtain ⟨_,⟨i,h,rfl⟩,l⟩ := naturalsLeast (fun n => ∃ i, k ≤ i ∧ a i = n)
      ⟨_,k,Nat.le_refl _,rfl⟩
    exact ⟨i,h,fun j p => l _ ⟨j,p,rfl⟩⟩
  let m := fun k => choose (step k)
  let f : Rate := Nat.rec (m 0) (fun _ prev => m (prev+1))
  have inc : Increases f :=
    increasesOfStep (fun k => (choose_spec (step (f k+1))).1)
  refine ⟨f,inc,?_⟩
  intro i j l
  cases i with
  | zero => exact (choose_spec (step 0)).2 _ (Nat.zero_le _)
  | succ i => exact (choose_spec (step (f i+1))).2 _ (inc (by omega))

end
end TreeColors
