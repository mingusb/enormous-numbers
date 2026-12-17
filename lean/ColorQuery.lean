import ColorMachine

/-! Query complexity of Boolean functions on Cantor space. An adaptive
query tree is free to inspect positions in any order. -/
namespace TreeColors
open Classical
noncomputable section
namespace Query

abbrev Tape := Nat → Bool

inductive Tree where
  | leaf (b : Bool)
  | ask (i : Nat) (left right : Tree)

def eval : Tree → Tape → Bool
  | .leaf b,_ => b
  | .ask i p q,x => if x i then eval q x else eval p x

def height : Tree → Nat
  | .leaf _ => 0
  | .ask _ p q => max (height p) (height q) + 1

def trace : Tree → Tape → List Nat
  | .leaf _,_ => []
  | .ask i p q,x => i :: (if x i then trace q x else trace p x)

theorem traceBound (t : Tree) (x : Tape) : (trace t x).length ≤ height t := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask i p q a b =>
    rw [trace,height,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.le_trans b (Nat.le_max_right ..)
    exact Nat.le_trans a (Nat.le_max_left ..)

theorem same (t : Tree) (x y : Tape) (h : ∀ i ∈ trace t x, x i = y i) :
    eval t x = eval t y := by
  induction t with
  | leaf => rfl
  | ask i p q a b =>
    rw [trace] at h
    have z := h i List.mem_cons_self
    rw [eval,eval,← z]
    by_cases w : x i = true
    · rw [ite_eq_left w] at h ⊢
      rw [ite_eq_left w]
      exact b (fun j l => h j (List.mem_cons_of_mem _ l))
    rw [ite_eq_right w] at h ⊢
    rw [ite_eq_right w]
    exact a (fun j l => h j (List.mem_cons_of_mem _ l))

def One (i : Nat) : Tape := fun t => decide (i = t)
def Blank : Tape := fun _ => false

theorem sensitive {t : Tree} {k : Nat}
    (h : ∀ i < k, eval t Blank ≠ eval t (One i)) : k ≤ height t := by
  have sub : List.range k ⊆ trace t Blank := by
    intro i l
    apply Classical.byContradiction
    intro no
    apply h i (List.mem_range.mp l)
    apply same
    intro j p
    have w : i ≠ j := fun e => no (e.symm ▸ p)
    simp [Blank,One,w]
  have u := (List.nodup_range (n:=k)).length_le_of_subset sub
  rw [List.length_range] at u
  exact Nat.le_trans u (traceBound t Blank)

def Local (f : Tape → Bool) :=
  ∀ x, ∃ n, ∀ y, Agree n x y → f x = f y

def Uniform (f : Tape → Bool) (k : Nat) :=
  ∀ x y, Agree k x y → f x = f y

/-- Compactness: pointwise finite dependence on bits implies a
uniform prefix length. -/
theorem uniform {f} (p : Local f) : ∃ k, Uniform f k := by
  let P := fun k x => ∃ y, Agree k x y ∧ f x ≠ f y
  have m : Menus P := by
    constructor
    · rintro i j x y l e ⟨z,s,b⟩
      by_cases r : f x = f y
      · exact ⟨z,fun t w => (e t w).symm.trans (s t (by omega)),r ▸ b⟩
      exact ⟨x,fun t w => (e t w).symm,Ne.symm r⟩
    exact fun i => ⟨[true,false],fun {_ x} _ _ => by cases x i <;> simp⟩
  apply Classical.byContradiction
  intro no
  have v (j : Nat) : ∃ k ≥ j, ∃ x, P k x := by
    refine ⟨j,Nat.le_refl _,?_⟩
    apply Classical.byContradiction
    exact fun h => no ⟨j,fun x y e => Classical.byContradiction
      (fun r => h ⟨x,y,e,r⟩)⟩
  obtain ⟨x,s⟩ := compactPlay m v
  obtain ⟨k,b⟩ := p x
  obtain ⟨y,e,d⟩ := s k
  exact d (b y e)

def write (k : Nat) (b : Bool) (x : Tape) : Tape :=
  fun j => if j = k then b else x j

def table : Nat → (Tape → Bool) → Tree
  | 0,f => .leaf (f Blank)
  | k+1,f => .ask k (table k (f ∘ write k false)) (table k (f ∘ write k true))

theorem tableHeight (k : Nat) (f : Tape → Bool) : height (table k f) = k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [table,height,ih,ih,Nat.max_self]

theorem tableOK {k f} (h : Uniform f k) (x : Tape) : eval (table k f) x = f x := by
  induction k generalizing f with
  | zero => exact h Blank x (fun _ l => False.elim (Nat.not_lt_zero _ l))
  | succ k ih =>
    have a (b) : Uniform (f ∘ write k b) k := by
      intro s t e
      apply h
      intro j l
      by_cases w : j = k
      · simp [write,w]
      simp only [write,ite_eq_right w]
      exact e j (by omega)
    have eq (b) (e : x k = b) : write k b x = x := by
      funext j
      by_cases w : j = k
      · simp [write,w,e]
      exact ite_eq_right w
    rw [table,eval,ih (a true),ih (a false)]
    cases e : x k <;> simp [eq _ e]

def Depth (f : Tape → Bool) (k : Nat) :=
  ∃ t, (∀ x, eval t x = f x) ∧ height t = k

def Optimal (f : Tape → Bool) (k : Nat) := Depth f k ∧ ∀ j, Depth f j → k ≤ j

theorem attainable {f} (h : Local f) : ∃ k, Optimal f k := by
  obtain ⟨b,r⟩ := uniform h
  exact naturalsLeast (Depth f) ⟨b,table b f,tableOK r,tableHeight b f⟩

end Query

end
end TreeColors
