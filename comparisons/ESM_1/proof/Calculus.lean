import Init


/- TreeColors -/
namespace TreeColors
open Classical
noncomputable section

structure Tree : Type 1 where
  branches : Type
  child : branches → Tree

abbrev Scene := Nat → Tree

def add (x : Tree) (s : Scene) : Scene
  | 0 => x
  | n+1 => s n

abbrev Board (k : Nat) := Fin k → Fin k → Prop × Prop

def Palette : Nat → Nat → Type
  | 0,k => Board k
  | d+1,k => Board k × (Palette d (k+1) → Prop)
end
end TreeColors

/- ColorDiagonal -/
namespace TreeColors
open Classical
noncomputable section

abbrev Rate := Nat → Nat

abbrev Operator := Rate → Rate

def repeatOp {α : Type} (T : α → α) : Nat → α → α
  | 0,x => x
  | n+1,x => T (repeatOp T n x)
end
end TreeColors

/- ColorTypes -/
namespace TreeColors
noncomputable section

theorem repeatAdd {α : Type} (f : α → α) (i j : Nat) (x : α) :
    repeatOp f (i+j) x = repeatOp f j (repeatOp f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,repeatOp,ih,repeatOp]
end
end TreeColors

/- ColorScale -/
namespace TreeColors
noncomputable section

/-- Zero arrows is multiplication. One is exponentiation, two give
power towers, and the next operation repeats the preceding one. -/
def arrows (a : Nat) : Nat → Rate
  | 0 => fun x => a*x
  | r+1 => fun x => repeatOp (arrows a r) x 1

theorem squareBound (n : Nat) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction h with
  | refl => decide
  | @step n l ih =>
    have w : 4*n ≤ n*n := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    change 4 ≤ n at l
    omega
end
end TreeColors

/- ColorCompact -/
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

def Agree {A : Type} (k : Nat) (x y : Nat → A) := ∀ i, i < k → x i = y i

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
end
end TreeColors

/- ColorVectors -/
namespace TreeColors
noncomputable section
namespace Vectors

theorem turn {A : Type} (f : A → A) (i : Nat) (n : A) :
    repeatOp f (i+1) n = repeatOp f i (f n) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg f ih
end Vectors
end
end TreeColors

/- ColorRamsey -/
namespace TreeColors
open Classical
noncomputable section
namespace Ramsey

theorem weak {f} (a : Increases f) {i j} (p : i ≤ j) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le p with e|e
  · rw [e];exact Nat.le_refl _
  exact Nat.le_of_lt (a e)
end Ramsey
end
end TreeColors

/- ColorPlot -/
namespace TreeColors
noncomputable section
namespace PlotScale

def unit (x : Nat) := arrows x (x-2) x

/-- Arrow functions grow strictly in the right argument, and for
positive inputs their values exceed their arguments. -/
theorem vertical {a : Nat} (h : 2 ≤ a) (k : Nat) :
    Increases (arrows a k) ∧ ∀ x, 1 ≤ x → x < arrows a k x := by
  induction k with
  | zero =>
    constructor
    · intro i j l
      exact Nat.mul_lt_mul_of_pos_left l (by omega : 0 < a)
    intro x p
    change x < a*x
    have t := Nat.mul_le_mul_right x h
    omega
  | succ k ih =>
    have up (i : Nat) : i < repeatOp (arrows a k) i 1 := by
      induction i with
      | zero => exact Nat.lt_succ_self _
      | succ i u => exact Nat.lt_of_le_of_lt u (ih.2 _ (by omega))
    exact ⟨increasesOfStep (fun i => ih.2 _ (Nat.lt_of_le_of_lt
        (Nat.zero_le i) (up i))),fun x _ => up x⟩

theorem level {a x : Nat} (h : 2 ≤ a) (k : Nat) :
    arrows a k x ≤ arrows a (k+1) x := by
  cases x with
  | zero =>
    cases k with
    | zero => exact (show a*0 ≤ 1 by rw [Nat.mul_zero];omega)
    | succ => exact Nat.le_refl _
  | succ x =>
    have p : x+1 ≤ arrows a (k+1) x := by
      cases x with
      | zero => exact Nat.le_refl _
      | succ x => exact (vertical h (k+1)).2 _ (Nat.succ_pos _)
    exact Ramsey.weak (vertical h k).1 p

theorem bases {a b : Nat} (h : 2 ≤ a) (l : a ≤ b) (k : Nat) :
    ∀ x y, x ≤ y → arrows a k x ≤ arrows b k y := by
  induction k with
  | zero => exact fun _ _ u => Nat.mul_le_mul l u
  | succ k ih =>
    intro x y u
    have step (j : Nat) : arrows a (k+1) j ≤ arrows b (k+1) j := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j s => exact ih _ _ s
    exact Nat.le_trans (step x) (Ramsey.weak (vertical (Nat.le_trans h l) (k+1)).1 u)

theorem levels {a i j : Nat} (h : 2 ≤ a) (l : i ≤ j) (x : Nat) :
    arrows a i x ≤ arrows a j x := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (level h _)

theorem rise {x} (h : 4 ≤ x) : x < unit x :=
  (vertical (by omega : 2 ≤ x) (x-2)).2 _ (by omega)

theorem monotone {x y} (h : 4 ≤ x) (l : x ≤ y) : unit x ≤ unit y :=
  Nat.le_trans (bases (by omega : 2 ≤ x) l (x-2) _ _ l)
    (levels (by omega : 2 ≤ y) (by omega : x-2 ≤ y-2) y)

theorem iterBound {x} (h : 4 ≤ x) (i : Nat) : 4 ≤ repeatOp unit i x := by
  induction i with
  | zero => exact h
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (rise ih))
end PlotScale
end
end TreeColors

/- ColorMachine -/
namespace TreeColors
noncomputable section
namespace Machine

inductive Expr where
  | zero | x | y | z
  | inc (e : Expr)
  | dec (e : Expr)
  | mul (e f : Expr)
  | test (e t f : Expr)
  | call (e f g : Expr)
open Expr

def cost : Expr → Nat
  | zero | x | y | z => 1
  | inc e | dec e => cost e + 1
  | mul e f => cost e + cost f + 1
  | test e f g | call e f g => cost e + cost f + cost g + 1

/-- A finite derivation is the evidence of termination. At a test
only the selected branch has to halt. -/
inductive Eval (p : Expr) : Expr → Nat → Nat → Nat → Nat → Prop
  | lit {a b c} : Eval p zero a b c 0
  | vx {a b c} : Eval p x a b c a
  | vy {a b c} : Eval p y a b c b
  | vz {a b c} : Eval p z a b c c
  | up {e a b c u} : Eval p e a b c u → Eval p (inc e) a b c (u+1)
  | down {e a b c u} : Eval p e a b c u → Eval p (dec e) a b c (u-1)
  | product {e f a b c u v} : Eval p e a b c u → Eval p f a b c v →
      Eval p (mul e f) a b c (u*v)
  | yes {e f g a b c u} : Eval p e a b c 0 → Eval p f a b c u →
      Eval p (test e f g) a b c u
  | no {e f g a b c u v} : Eval p e a b c (v+1) → Eval p g a b c u →
      Eval p (test e f g) a b c u
  | run {e f g a b c i j k u} : Eval p e a b c i → Eval p f a b c j →
      Eval p g a b c k → Eval p p i j k u → Eval p (call e f g) a b c u

def Output (n v : Nat) :=
  ∃ p e, cost p + cost e ≤ n ∧ Eval p e n 0 0 v

def best (n : Nat) := peak (Output n)
end Machine
namespace Machine
open Expr

theorem unique {p e a b c u} (h : Eval p e a b c u) :
    ∀ {v}, Eval p e a b c v → u = v := by
  induction h with
  | lit | vx | vy | vz => intro v t; cases t; rfl
  | up _ ih =>
    intro v t
    cases t with
    | up h => exact congrArg (fun j => j+1) (ih h)
  | down _ ih =>
    intro v t
    cases t with
    | down h => exact congrArg (fun j => j-1) (ih h)
  | product _ _ i j =>
    intro v t
    cases t with
    | product h l => rw [i h,j l]
  | yes _ _ i j =>
    intro v t
    cases t with
    | yes _ l => exact j l
    | no h _ => cases i h
  | no _ _ i j =>
    intro v t
    cases t with
    | no _ l => exact j l
    | yes h _ => cases i h
  | run _ _ _ _ i j k z =>
    intro v t
    cases t with
    | run h l m w =>
      rw [← i h,← j l,← k m] at w
      exact z w

theorem costs (e : Expr) : 0 < cost e := by cases e <;> simp [cost]

def leaves := [zero,x,y,z]

def layer (l : List Expr) : List Expr :=
  leaves ++ (l.map inc ++ l.map dec) ++
    l.flatMap (fun e => l.map (mul e)) ++
    l.flatMap (fun e => l.flatMap (fun f => l.map (test e f) ++ l.map (call e f)))

def pool : Nat → List Expr
  | 0 => []
  | n+1 => layer (pool n)

theorem cover (n : Nat) (e : Expr) (h : cost e ≤ n) : e ∈ pool n := by
  induction n generalizing e with
  | zero => exact False.elim (Nat.not_le_of_lt (costs e) h)
  | succ n ih =>
    rw [pool,layer]
    simp only [List.mem_append,List.mem_map,List.mem_flatMap]
    cases e with
    | zero => left; left; left; exact List.mem_cons_self
    | x => left; left; left; simp [leaves]
    | y => left; left; left; simp [leaves]
    | z => left; left; left; simp [leaves]
    | inc e =>
      rw [cost] at h
      exact .inl (.inl (.inr (.inl ⟨e,ih e (by omega),rfl⟩)))
    | dec e =>
      rw [cost] at h
      exact .inl (.inl (.inr (.inr ⟨e,ih e (by omega),rfl⟩)))
    | mul e f =>
      rw [cost] at h
      exact .inl (.inr ⟨e,ih e (by omega),f,ih f (by omega),rfl⟩)
    | test e f g =>
      rw [cost] at h
      exact .inr ⟨e,ih e (by omega),f,ih f (by omega),
        .inl ⟨g,ih g (by omega),rfl⟩⟩
    | call e f g =>
      rw [cost] at h
      exact .inr ⟨e,ih e (by omega),f,ih f (by omega),
        .inr ⟨g,ih g (by omega),rfl⟩⟩

/-- A finite family of partial functions has a bounded range on
one input. This argument never tries to decide termination. -/
theorem boundOn {A : Type} (l : List A) (P : A → Nat → Prop)
    (single : ∀ a i j, P a i → P a j → i = j) :
    ∃ b, ∀ a ∈ l, ∀ v, P a v → v ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,u⟩ := ih
    by_cases t : ∃ v, P a v
    · obtain ⟨v,s⟩ := t
      refine ⟨b+v,?_⟩
      intro r e w h
      rcases List.mem_cons.mp e with eq|eq
      · subst r; rw [single _ _ _ h s]; exact Nat.le_add_left ..
      exact Nat.le_trans (u r eq w h) (Nat.le_add_right ..)
    refine ⟨b,?_⟩
    intro r e w h
    rcases List.mem_cons.mp e with eq|eq
    · subst r; exact False.elim (t ⟨w,h⟩)
    exact u r eq w h

theorem bestSpec {n} (h : 2 ≤ n) : Peak (Output n) (best n) := by
  let pairs := (pool n).flatMap (fun p => (pool n).map (Prod.mk p))
  obtain ⟨b,u⟩ := boundOn pairs (fun t => Eval t.1 t.2 n 0 0)
    (fun _ _ _ a c => unique a c)
  apply hasPeak (b:=b)
  · rintro v ⟨p,e,l,w⟩
    exact u (p,e) (List.mem_flatMap.mpr ⟨p,cover n p (by omega),List.mem_map.mpr
      ⟨e,cover n e (by omega),rfl⟩⟩) v w
  exact ⟨0,zero,zero,h,.lit⟩

theorem exceed {n p e v} (h : cost p + cost e < n)
    (r : Eval p e n 0 0 v) : v < best n := by
  have u := costs p
  have w := costs e
  apply (bestSpec (by omega : 2 ≤ n)).2 (v+1)
  exact ⟨p,inc e,by rw [cost];omega,.up r⟩
end Machine
end
end TreeColors

/- ColorMachineScale -/
namespace TreeColors
noncomputable section
namespace Machine
open Expr

/-- The second argument selects iteration (zero) or the arrow
recursion (rank plus one). -/
def routine := test y
  (test z x (call (call x (dec x) x) zero (dec z)))
  (test (dec y) (mul x z)
    (test z (inc zero) (call x (dec y) (call x y (dec z)))))

def main := call x zero (call x (dec x) x)

theorem exactSize : cost routine + cost main = 41 := by decide +kernel

theorem small : cost routine + cost main < 64 :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq exactSize) (by decide)

theorem rankRun (k b a : Nat) : Eval routine routine a (k+1) b (arrows a k b) := by
  induction k generalizing b with
  | zero => exact .no .vy (.yes (.down .vy) (.product .vx .vz))
  | succ k ih =>
    induction b with
    | zero => exact .no .vy (.no (.down .vy) (.yes .vz (.up .lit)))
    | succ b hb =>
      exact .no .vy (.no (.down .vy) (.no .vz
        (.run .vx (.down .vy) (.run .vx .vy (.down .vz) hb) (ih _))))

theorem unitRun {a : Nat} (l : 4 ≤ a) (b c : Nat) :
    Eval routine (call x (dec x) x) a b c (PlotScale.unit a) := by
  apply Eval.run .vx (.down .vx) .vx
  rw [show a-1 = a-2+1 by omega]
  exact rankRun _ _ _

theorem outerRun {a : Nat} (h : 4 ≤ a) (k : Nat) :
    Eval routine routine a 0 k (repeatOp PlotScale.unit k a) := by
  induction k generalizing a with
  | zero => exact .yes .vy (.yes .vz .vx)
  | succ k ih =>
    rw [Vectors.turn]
    have t := PlotScale.rise h
    exact .yes .vy (.no .vz
      (.run (unitRun h ..) .lit (.down .vz) (ih (by omega))))

theorem demonstration {n} (h : 4 ≤ n) :
    Eval routine main n 0 0 (repeatOp PlotScale.unit (PlotScale.unit n) n) :=
  .run .vx .lit (unitRun h ..) (outerRun h _)

theorem lower {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (PlotScale.unit n) n < best n :=
  exceed (Nat.lt_of_lt_of_le small h) (demonstration (by omega))
end Machine
namespace PlotScale

theorem steps {n} (h : 4 ≤ n) {k : Nat} (p : 0 < k) : n < repeatOp unit k n := by
  have b (i : Nat) : n+i ≤ repeatOp unit i n := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (rise (iterBound h i))
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p) (b k)
end PlotScale
end
end TreeColors

/- ColorStream -/
namespace TreeColors
open Classical
noncomputable section
namespace Scan
open Machine

structure Box where
  p : Expr
  e : Expr
  q : Expr
  d : Expr

def Size (n : Nat) (b : Box) :=
  cost b.p + cost b.e ≤ n ∧ cost b.q + cost b.d ≤ n
end Scan
namespace PlotScale

theorem iterMono {m n} (l : 4 ≤ m) (h : m ≤ n) (i : Nat) :
    repeatOp unit i m ≤ repeatOp unit i n := by
  induction i with
  | zero => exact h
  | succ i ih => exact monotone (iterBound l i) ih
end PlotScale
end
end TreeColors

/- ColorRewrite -/
namespace TreeColors
open Classical
noncomputable section

def minimum (P : Nat → Prop) : Nat :=
  if h : ∃ i, P i then choose (naturalsLeast P h) else 0

theorem minimumSpec {P : Nat → Prop} (h : ∃ i, P i) :
    P (minimum P) ∧ ∀ j, P j → minimum P ≤ j := by
  unfold minimum
  rw [dite_eq_left h]
  exact choose_spec (naturalsLeast P h)
namespace Rewrite

inductive Path {A : Type} (R : A → A → Prop) : Nat → A → A → Prop
  | stay {a} : Path R 0 a a
  | via {k a b c} : R a b → Path R k b c → Path R (k+1) a c
section
variable {A : Type} {R : A → A → Prop} {a b z : A} {j k : Nat}

theorem chain (p : Path R j a b) (q : Path R k b z) : Path R (j+k) a z := by
  induction p with
  | stay => rw [Nat.zero_add]; exact q
  | via e _ ih => rw [Nat.succ_add]; exact .via e (ih q)
end
end Rewrite
end
end TreeColors

/- ColorMaximal -/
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

/- ColorUltra -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal

abbrev SetN := Nat → Prop

abbrev Collection := SetN → Prop

def Hit (l : List SetN) (i : Nat) := ∀ p ∈ l, p i

def From (F : Collection) (l : List SetN) := ∀ p ∈ l, F p

def Joint (F : Collection) :=
  ∀ l, From F l → ∀ k, ∃ i ≥ k, Hit l i

def both (p q : SetN) : SetN := fun i => p i ∧ q i

def opp (p : SetN) : SetN := fun i => ¬p i

structure Ultra (U : Collection) : Prop where
  wide : ∀ p, U p → ∀ n, ∃ i ≥ n, p i
  up : ∀ {p q}, U p → Sub p q → U q
  meet : ∀ {p q}, U p → U q → U (both p q)
  either : ∀ p, U p ∨ U (opp p)
variable {F U V : Collection}

theorem gather {X : Type} {C : Family (Family X)} (c : Chain C) (r : ∃ s, C s)
    (l : List X) (h : ∀ p ∈ l, union C p) : ∃ s, C s ∧ ∀ p ∈ l, s p := by
  induction l with
  | nil =>
    obtain ⟨s,b⟩ := r
    exact ⟨s,b,by simp⟩
  | cons a l ih =>
    obtain ⟨s,b,u⟩ := ih (fun _ p => h _ (List.mem_cons_of_mem _ p))
    obtain ⟨t,d,v⟩ := h _ List.mem_cons_self
    rcases c b d with w|w
    · refine ⟨t,d,?_⟩
      intro p l
      rcases List.mem_cons.mp l with rfl|e
      · exact v
      exact w (u p e)
    refine ⟨s,b,?_⟩
    intro p l
    rcases List.mem_cons.mp l with rfl|e
    · exact w v
    exact u p e

theorem fromJoin {l m : List SetN} (a : From F l) (b : From F m) : From F (l++m) :=
  fun p h => (List.mem_append.mp h).elim (a p) (b p)

theorem projectLeft {l m : List SetN} {i} (h : Hit (l++m) i) : Hit l i :=
  fun p e => h p (List.mem_append_left _ e)

theorem projectRight {l m : List SetN} {i} (h : Hit (l++m) i) : Hit m i :=
  fun p e => h p (List.mem_append_right _ e)

theorem compatible {p : SetN} (h : ∀ l, From U l → ∀ n, ∃ i ≥ n, Hit l i ∧ p i) :
    Joint (fun q => U q ∨ q = p) := by
  intro l e n
  let s := l.filter (fun q => decide (U q))
  have a : From U s := fun _ b => of_decide_eq_true (List.mem_filter.mp b).2
  obtain ⟨i,k,t,b⟩ := h s a n
  refine ⟨i,k,?_⟩
  intro q w
  rcases e q w with u|rfl
  · exact t q (List.mem_filter.mpr ⟨w,decide_eq_true u⟩)
  exact b

theorem maximalJoint (h : Joint F) :
    ∃ U, Sub F U ∧ Joint U ∧ ∀ V, Joint V → Sub U V → Sub V U := by
  let P := fun V : Collection => Joint (fun p => F p ∨ V p)
  have stable : ∀ C, Chain C → (∀ a, C a → P a) → P (union C) := by
    intro C c a l e n
    let s := l.filter (fun q => decide (¬F q))
    by_cases r : ∃ V, C V
    · have m : From (union C) s := by
        intro q w
        obtain ⟨b,t⟩ := List.mem_filter.mp w
        exact (e _ b).resolve_left (of_decide_eq_true t)
      obtain ⟨V,b,u⟩ := gather c r s m
      apply a V b l _ n
      intro q w
      by_cases v : F q
      · exact .inl v
      exact .inr (u _ (List.mem_filter.mpr ⟨w,decide_eq_true v⟩))
    apply h l _ n
    intro q w
    exact (e q w).resolve_right (fun ⟨V,b,_⟩ => r ⟨V,b⟩)
  obtain ⟨U,u,b⟩ := maximal P stable
  refine ⟨fun p => F p ∨ U p,fun _ v => .inl v,u,?_⟩
  intro V e sub p v
  have w : P V := by
    intro l z n
    exact e l (fun q r => (z q r).elim (fun t => sub (.inl t)) id) n
  exact .inr (b V w (fun _ t => sub (.inr t)) v)

theorem extend (h : Joint F) : ∃ U, Ultra U ∧ Sub F U := by
  obtain ⟨U,sub,w,mx⟩ := maximalJoint h
  have put (p : SetN) (e : ∀ l, From U l → ∀ n, ∃ i ≥ n, Hit l i ∧ p i) : U p :=
    mx _ (compatible e) (fun _ v => .inl v) (show U p ∨ p = p from .inr rfl)
  have cons {p : SetN} {l} (u : U p) (a : From U l) : From U (p::l) := by
    intro q b
    rcases List.mem_cons.mp b with rfl|r
    · exact u
    exact a q r
  refine ⟨U,⟨?_,?_,?_,?_⟩,sub⟩
  · intro p u n
    obtain ⟨i,t,b⟩ := w [p] (cons u (by simp [From])) n
    exact ⟨i,t,b _ List.mem_cons_self⟩
  · intro p q u s
    apply put
    intro l a n
    obtain ⟨i,t,b⟩ := w _ (cons u a) n
    exact ⟨i,t,fun r h => b r (List.mem_cons_of_mem _ h),s (b _ List.mem_cons_self)⟩
  · intro p q u v
    apply put
    intro l a n
    obtain ⟨i,t,b⟩ := w _ (cons u (cons v a)) n
    exact ⟨i,t,fun r h => b r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
      b _ List.mem_cons_self,b _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  intro p
  by_cases v : U (opp p)
  · exact .inr v
  left
  apply put
  intro l a n
  apply Classical.byContradiction
  intro e
  apply v
  apply put
  intro m b k
  obtain ⟨i,t,z⟩ := w _ (fromJoin a b) (n+k)
  exact ⟨i,by omega,projectRight z,fun s => e ⟨i,by omega,projectLeft z,s⟩⟩
namespace Ultra

theorem clean (u : Ultra U) {p} (a : U p) (b : U (opp p)) : False := by
  obtain ⟨_,_,e,t⟩ := u.wide _ (u.meet a b) 0
  exact t e

theorem compl (u : Ultra U) {p} (a : ¬U p) : U (opp p) := (u.either p).resolve_left a

theorem all (u : Ultra U) {p} (a : ∀ i, p i) : U p := by
  apply Classical.byContradiction
  intro b
  obtain ⟨i,_,e⟩ := u.wide _ (u.compl b) 0
  exact e (a i)

theorem eq (u : Ultra U) (v : Ultra V) (a : Sub U V) : U = V := by
  funext p
  apply propext
  refine ⟨fun e => a e,fun e => ?_⟩
  apply Classical.byContradiction
  intro b
  exact v.clean e (a (u.compl b))

theorem hit (u : Ultra U) {l} (a : From U l) : U (Hit l) := by
  induction l with
  | nil => exact u.all (by simp [Hit])
  | cons p l ih =>
    have e := ih (fun q b => a q (List.mem_cons_of_mem _ b))
    apply u.up (u.meet (a p List.mem_cons_self) e)
    intro i b q t
    rcases List.mem_cons.mp t with rfl|s
    · exact b.1
    exact b.2 q s

theorem joint (u : Ultra U) : Joint U := fun _ h => u.wide _ (u.hit h)
end Ultra
end Blocks
end
end TreeColors

/- ColorEllis -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal

def plus (i j : Nat) := i + j + 1

def lift (V : Collection) (p : SetN) : SetN := fun i => V (fun j => p (plus i j))

def mul (U V : Collection) : Collection := fun p => U (lift V p)
variable {U V W F : Collection}

theorem prod (u : Ultra U) (v : Ultra V) : Ultra (mul U V) := by
  constructor
  · intro p b n
    obtain ⟨i,h,c⟩ := u.wide _ b n
    obtain ⟨j,_,a⟩ := v.wide _ c 0
    exact ⟨plus i j,by unfold plus; omega,a⟩
  · intro p q b e
    exact u.up b (fun _ a => v.up a (fun _ t => e t))
  · intro p q b e
    exact u.up (u.meet b e) (fun _ a => v.meet a.1 a.2)
  intro p
  rcases u.either (lift V p) with a|a
  · exact .inl a
  exact .inr (u.up a (fun _ b => v.compl b))

theorem assoc (U V W : Collection) : mul (mul U V) W = mul U (mul V W) := by
  funext p
  unfold mul lift
  apply congrArg U
  funext i
  apply congrArg V
  funext j
  apply congrArg W
  funext k
  exact congrArg p (show plus (plus i j) k = plus i (plus j k) by unfold plus; omega)

def Holds (F U : Collection) := Ultra U ∧ Sub F U

def Stable (F : Collection) :=
  (∃ U, Holds F U) ∧ ∀ U V, Holds F U → Holds F V → Sub F (mul U V)

theorem close {C : Family Collection} (c : Chain C) (h : ∀ F, C F → Stable F) :
    Stable (union C) := by
  constructor
  · apply extend
    intro l e k
    by_cases b : ∃ F, C F
    · obtain ⟨F,m,t⟩ := gather c b l e
      obtain ⟨U,u,r⟩ := (h _ m).1
      exact u.joint l (fun p b => r (t p b)) k
    refine ⟨k,Nat.le_refl _,?_⟩
    intro p q
    obtain ⟨F,u,_⟩ := e p q
    exact False.elim (b ⟨F,u⟩)
  intro U V a b p w
  obtain ⟨F,m,t⟩ := w
  exact (h _ m).2 _ _ ⟨a.1,trans (into m) a.2⟩ ⟨b.1,trans (into m) b.2⟩ t

def push (F V : Collection) : Collection := fun p => ∀ U, Holds F U → mul U V p

def pull (F V W : Collection) : Collection :=
  fun p => F p ∨ ∃ q, W q ∧ p = lift V q

theorem bundle (v : Ultra V) (w : Ultra W) {l} (h : From (pull F V W) l) :
    ∃ q, W q ∧ ∀ U, Holds F U → mul U V q → U (Hit l) := by
  induction l with
  | nil => exact ⟨fun _ => True,w.all (fun _ => trivial),fun _ u _ => u.1.all (by simp [Hit])⟩
  | cons p l ih =>
    obtain ⟨q,a,b⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have one : ∃ s, W s ∧ ∀ U, Holds F U → mul U V s → U p := by
      rcases h p List.mem_cons_self with t|⟨s,u,e⟩
      · exact ⟨fun _ => True,w.all (fun _ => trivial),fun _ r _ => r.2 t⟩
      rw [e]
      exact ⟨s,u,fun _ _ t => t⟩
    obtain ⟨s,m,r⟩ := one
    refine ⟨both s q,w.meet m a,?_⟩
    intro U u t
    have y := prod u.1 v
    have d := r _ u (y.up t (fun _ x => x.1))
    have e := b _ u (y.up t (fun _ x => x.2))
    apply u.1.up (u.1.meet d e)
    intro i j x z
    rcases List.mem_cons.mp z with rfl|g
    · exact j.1
    exact j.2 x g

theorem image (v : Ultra V) (w : Ultra W) (a : Sub (push F V) W) :
    ∃ U, Holds F U ∧ mul U V = W := by
  have h : Joint (pull F V W) := by
    intro l e n
    obtain ⟨p,b,r⟩ := bundle v w e
    have f : ∃ U, Holds F U ∧ mul U V p := by
      apply Classical.byContradiction
      intro d
      apply w.clean b
      apply a
      intro U u
      exact (prod u.1 v).compl (fun t => d ⟨U,u,t⟩)
    obtain ⟨U,u,t⟩ := f
    exact u.1.wide _ (r U u t) n
  obtain ⟨U,u,s⟩ := extend h
  exact ⟨U,⟨u,fun _ z => s (.inl z)⟩,
    (w.eq (prod u v) (fun p z => s (.inr ⟨p,z,rfl⟩))).symm⟩

theorem idempotent : ∃ U, Ultra U ∧ mul U U = U := by
  obtain ⟨F,b,mx⟩ := maximal Stable (fun _ => close)
  obtain ⟨V,v⟩ := b.1
  have a : Sub F (push F V) := fun _ t U u => b.2 U V u v t
  have ps : Stable (push F V) := by
    constructor
    · exact ⟨mul V V,prod v.1 v.1,fun _ h => h V v⟩
    intro W X w x p e
    obtain ⟨U,u,rfl⟩ := image v.1 x.1 x.2
    rw [← assoc]
    exact e _ ⟨prod w.1 u.1,b.2 W U ⟨w.1,trans a w.2⟩ u⟩
  obtain ⟨M,m,e⟩ := image v.1 v.1 (trans (mx _ ps a) v.2)
  have key (U) (u : Ultra U) :
      Sub (pull F V V) U ↔ Sub F U ∧ mul U V = V := by
    constructor
    · intro c
      exact ⟨fun _ t => c (.inl t),
        (v.1.eq (prod u v.1) (fun p z => c (.inr ⟨p,z,rfl⟩))).symm⟩
    intro c p z
    rcases z with t|⟨q,y,rfl⟩
    · exact c.1 t
    show mul U V q
    rwa [c.2]
  have ks : Stable (pull F V V) := by
    constructor
    · exact ⟨M,m.1,(key _ m.1).mpr ⟨m.2,e⟩⟩
    intro W X w x
    obtain ⟨g,d⟩ := (key _ w.1).mp w.2
    obtain ⟨j,k⟩ := (key _ x.1).mp x.2
    exact (key _ (prod w.1 x.1)).mpr
      ⟨b.2 _ _ ⟨w.1,g⟩ ⟨x.1,j⟩,by rw [assoc,k,d]⟩
  exact ⟨V,v.1,((key _ v.1).mp (trans (mx _ ks (fun _ t => .inl t)) v.2)).2⟩
end Blocks
end
end TreeColors

/- ColorSums -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal
open Ramsey
variable {U : Collection}

abbrev Test := List Nat → Prop

def mergeTest (x : Nat) (P : Test) : Test
  | [] => False
  | y::w => P (plus x y :: w)
end Blocks
end
end TreeColors

/- ColorTime -/
namespace TreeColors
noncomputable section
namespace Calculus
open Rewrite PlotScale

def Bounds (f g : Rate) := ∀ x y, 4 ≤ x → x ≤ y → f x ≤ g y

theorem repeatBound {f g : Rate} (h : Bounds f g) (s : ∀ i, 4 ≤ i → i ≤ f i)
    {x y} (u : 4 ≤ x) (v : x ≤ y) {j k : Nat} (l : j ≤ k) :
    repeatOp f j x ≤ repeatOp g k y := by
  have a (i) : 4 ≤ repeatOp f i x := by
    induction i with
    | zero => exact u
    | succ i ih => exact Nat.le_trans ih (s _ ih)
  have b (i) : repeatOp f i x ≤ repeatOp g i y := by
    induction i with
    | zero => exact v
    | succ i ih => exact h _ _ (a i) ih
  induction l with
  | refl => exact b j
  | @step m _ ih => exact Nat.le_trans (s _ (a j)) (h _ _ (a j) ih)
end Calculus
end
end TreeColors

/- ColorRich -/
namespace TreeColors
open Classical
noncomputable section
namespace Alphabet
open Blocks Maximal

def pair (i j : Nat) := (i+j)*(i+j)+i+1

theorem pairLT {i j x y} (h : i+j < x+y) : pair i j < pair x y := by
  have s := Nat.mul_le_mul h h
  change (i+j+1)*(i+j+1) ≤ (x+y)*(x+y) at s
  rw [Nat.succ_mul,Nat.mul_succ] at s
  unfold pair
  omega

theorem pairInj {i j x y} (h : pair i j = pair x y) : i = x ∧ j = y := by
  have e : i+j = x+y :=
    Nat.le_antisymm (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pairLT a) h.symm))
      (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pairLT a) h))
  unfold pair at h
  rw [e] at h
  omega
end Alphabet
end
end TreeColors

/- ColorStairScale -/
namespace TreeColors
noncomputable section
namespace Stair
open PlotScale

/-- Auxiliary lower bounds only. The record uses neither the hierarchy
nor the coding of vectors as lists. -/
def layer : Nat → Rate
  | 0 => unit
  | r+1 => fun n => repeatOp (layer r) n n

theorem iterUp {f : Rate} (s : ∀ x, 4 ≤ x → x < f x) {x} (h : 4 ≤ x)
    (i : Nat) : x+i ≤ repeatOp f i x := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (s _ (by omega))

theorem grows (r n) (h : 4 ≤ n) : n < layer r n := by
  induction r generalizing n with
  | zero => exact rise h
  | succ r ih =>
    rw [layer]
    dsimp only
    have a := iterUp ih h n
    omega

theorem mono (r) : Calculus.Bounds (layer r) (layer r) := by
  induction r with
  | zero => exact fun _ _ h l => monotone h l
  | succ r ih =>
    intro x y h l
    exact Calculus.repeatBound ih (fun _ a => Nat.le_of_lt (grows r _ a)) h l l
end Stair
end
end TreeColors

/- ColorFrontLimit -/
namespace TreeColors
open Classical
noncomputable section
namespace Front
open Ramsey

theorem order {f} (p : Increases f) (i) : f 0 + i ≤ f i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (p (Nat.lt_succ_self _))
end Front
end
end TreeColors

/- ColorFactors -/
namespace TreeColors
noncomputable section
namespace Ratio

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

theorem divides {i k} (p : 0 < i) (q : i ≤ k) : i ∣ fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fact]
    by_cases e : i = k+1
    · subst i;exact Nat.dvd_mul_right ..
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left ..)

theorem factPos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih
end Ratio
end
end TreeColors

/- ColorSand -/
namespace TreeColors
open Classical
noncomputable section
namespace Sand

abbrev Log := Int → Nat
end Sand
namespace Sand

def triangle : Nat → Nat
  | 0 => 0
  | k+1 => triangle k + (k+1)

def cap (m : Nat) (i : Int) := triangle (m-i.natAbs)
variable {u : Log} {m : Nat} {i : Int}

def budget (m : Nat) (u : Log) : List Int → Nat
  | [] => 0
  | i::l => cap m i - u i + budget m u l
end Sand
end
end TreeColors

/- ColorRegister -/
namespace TreeColors
noncomputable section
namespace Register
open Ratio

theorem translate {a m : Nat} (cp : Nat.Coprime a m) (p : 0 < m) (x y : Nat) :
    ∃ t, (x+a*t)%m = y%m := by
  let f := fun i => (x+a*i)%m
  have inj : ((List.range m).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ v l e
    have r : x+a*j = x+a*i+a*(j-i) := by
      rw [Nat.mul_sub];have := Nat.mul_le_mul_left a (Nat.le_of_lt l);omega
    change (x+a*i)%m = (x+a*j)%m at e
    rw [r] at e
    have q : m ∣ a*(j-i) := by
      obtain ⟨u,v,h⟩ := Nat.mod_eq_mod_iff.mp e
      have w : a*(j-i) = u*m-v*m := by omega
      rw [w]
      exact Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
    have g := Nat.le_of_dvd (show 0 < j-i by omega) (cp.symm.dvd_of_dvd_mul_left q)
    have := List.mem_range.mp v
    omega
  apply Classical.byContradiction
  intro h
  have dis : y%m ∉ (List.range m).map f := by
    intro v
    obtain ⟨t,_,e⟩ := List.mem_map.mp v
    exact h ⟨t,e⟩
  have e := List.nodup_cons.mpr ⟨dis,inj⟩
  have u : (y%m :: (List.range m).map f).length ≤ (List.range m).length := by
    apply e.length_le_of_subset
    intro v t
    rcases List.mem_cons.mp t with rfl|s
    · exact List.mem_range.mpr (Nat.mod_lt _ p)
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp s
    exact List.mem_range.mpr (Nat.mod_lt _ p)
  simp at u;omega
end Register
end
end TreeColors

/- ColorBoundary -/
namespace TreeColors
noncomputable section
namespace Octahedron

abbrev Test (A : Type) := List A → Bool
variable {A B : Type}

def cone (a : A) (f : Test A) : Test A := fun l => f (a::l)

def boundary (f : Test A) : Test A
  | [] => false
  | a::l => f l ^^ boundary (cone a f) l
end Octahedron
end
end TreeColors

/- ColorStake -/
namespace TreeColors
noncomputable section
namespace Bid
open Machine Expr Scan

def lowBit := test z zero (test (dec z) (inc zero) (call zero zero (dec (dec z))))

def minus := test (dec y) zero (test z (dec y) (call zero (dec y) (dec z)))

def proc := test x (test y lowBit minus) routine

theorem rankRun (k b a : Nat) (h : 4 ≤ a) : Eval proc proc a (k+1) b (arrows a k b) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    exact .no .vx (.no .vy (.yes (.down .vy) (.product .vx .vz)))
  | succ k ih =>
    induction b with
    | zero =>
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      exact .no .vx (.no .vy (.no (.down .vy) (.yes .vz (.up .lit))))
    | succ b hb =>
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      exact .no .vx (.no .vy (.no (.down .vy) (.no .vz
        (.run .vx (.down .vy) (.run .vx .vy (.down .vz) hb) (ih _)))))

theorem unitRun {a} (l : 4 ≤ a) (b c : Nat) :
    Eval proc (call x (dec x) x) a b c (PlotScale.unit a) := by
  apply Eval.run .vx (.down .vx) .vx
  rw [show a-1 = a-2+1 by omega]
  exact rankRun _ _ _ l

theorem outer {a} (h : 4 ≤ a) (k : Nat) :
    Eval proc proc a 0 k (repeatOp PlotScale.unit k a) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    exact .no .vx (.yes .vy (.yes .vz .vx))
  | succ k ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [Vectors.turn]
    have t := PlotScale.rise h
    exact .no .vx (.yes .vy (.no .vz
      (.run (unitRun h ..) .lit (.down .vz) (ih (by omega)))))

theorem sub (i j) : Eval proc proc 0 (i+1) j (i-j) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_sub];exact .yes .vx (.no .vy (.yes (.down .vy) .lit))
  | succ i ih =>
    cases j with
    | zero => exact .yes .vx (.no .vy (.no (.down .vy) (.yes .vz (.down .vy))))
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact .yes .vx (.no .vy (.no (.down .vy) (.no .vz
        (.run .lit (.down .vy) (.down .vz) (ih j)))))
end Bid
end
end TreeColors

/- ColorIncidence -/
namespace TreeColors
noncomputable section
namespace Incidence
open Vectors
variable {n d : Nat} {v w : Board d} {f : Vertex → Vertex}

theorem capacity {A : Type} {s m} {x y : Nat → A}
    (h : ∀ i, i < s → ∃ j, j < m ∧ x i = y j)
    (p : ∀ i j, i < s → j < s → x i = x j → i = j) : s ≤ m := by
  have z : ((List.range s).map x).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun r t l e => Nat.ne_of_lt l
      (p _ _ (List.mem_range.mp r) (List.mem_range.mp t) e)
  have e : (List.range s).map x ⊆ (List.range m).map y := by
    intro a r
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp r
    obtain ⟨j,q,b⟩ := h i (List.mem_range.mp t)
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr q,b.symm⟩
  simpa using z.length_le_of_subset e
end Incidence
end
end TreeColors

/- ColorOpen -/
namespace TreeColors
open Classical
noncomputable section
namespace OpenSet
open Blocks Ramsey
variable {U : Collection} {A : Type}

abbrev tail (x : Rate) := fun i => x (i+1)

def obey (test : A → SetN) (advance : A → Nat → A) : Nat → A → Rate → Prop
  | 0,_,_ => True
  | k+1,a,x => test a (x 0) ∧ obey test advance k (advance a (x 0)) (tail x)

theorem fusion (u : Ultra U) (test : A → SetN) (advance : A → Nat → A)
    (good : ∀ a, U (test a)) (initial : List A) :
    ∃ f, Increases f ∧ ∀ g, Increases g → ∀ a ∈ initial, ∀ k, obey test advance k a (f ∘ g) := by
  have pick (P : Nat × List A) : ∃ n, P.1 ≤ n ∧ ∀ a ∈ P.2, test a n := by
    have t : From U (P.2.map test) := by
      intro p h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact good _
    obtain ⟨n,v,e⟩ := u.joint _ t P.1
    exact ⟨n,v,fun a l => e _ (List.mem_map.mpr ⟨a,l,rfl⟩)⟩
  let move := fun P : Nat × List A =>
    let n := choose (pick P)
    (n+1,P.2 ++ P.2.map (fun a => advance a n))
  let s := fun i => repeatOp move i (0,initial)
  let f := fun i => choose (pick (s i))
  have ab (i) : f i < f (i+1) := (choose_spec (pick (s (i+1)))).1
  have keep {a i j} (h : i ≤ j) (l : a ∈ (s i).2) : a ∈ (s j).2 := by
    induction h with
    | refl => exact l
    | step _ ih => exact List.mem_append_left _ ih
  have walk (k a g) (v : Increases g) (l : a ∈ (s (g 0)).2) :
      obey test advance k a (f ∘ g) := by
    induction k generalizing a g with
    | zero => trivial
    | succ k ih =>
      refine ⟨(choose_spec (pick (s (g 0)))).2 _ l,?_⟩
      apply ih _ (tail g) (fun _ _ h => v (Nat.succ_lt_succ h))
      exact keep (show g 0+1 ≤ g (0+1) from v (Nat.lt_succ_self _))
        (List.mem_append_right _ (List.mem_map.mpr ⟨a,l,rfl⟩))
  exact ⟨f,increasesOfStep ab,fun g v a l k => walk k a g v (keep (Nat.zero_le _) l)⟩

abbrev Event := Rate → Prop

def sectionAt (P : Event) (a : Nat) : Event := fun x => P (fun i => match i with
  | 0 => a
  | j+1 => x j)

def openEvent (P : Event) := ∀ x, P x → ∃ k, ∀ y, Agree k x y → P y

theorem composePrefix (P : Event) (x : Rate) :
    sectionAt P (x 0) (tail x) = P x := by
  unfold sectionAt
  congr 1
  funext i;cases i <;> rfl

def same (P : Event) (f : Rate) :=
  ∀ x y, Increases x → Increases y → (P (f ∘ x) ↔ P (f ∘ y))
end OpenSet
end
end TreeColors

/- ColorBeacons -/
namespace TreeColors
noncomputable section
namespace Beacons
open Ramsey Machine Scan OpenSet

theorem skips {i j : Nat} (p : i ≤ j) :
    Increases (fun k => if k=0 then i else j+k) := by
  apply increasesOfStep
  intro t
  split <;> simp <;> omega

theorem forced {x : Rate} (h : Increases x) (g : Rate)
    (u : same (fun y => y 1 ≤ g (y 0)) x) (i) : g (x i) < x (i+1) := by
  let j := i+g (x i)
  have a := u (fun k => i+k) (fun k => if k=0 then i else j+k)
    (fun _ _ p => Nat.add_lt_add_left p _) (skips (by unfold j;omega))
  simp at a
  have b := Front.order h (j+1)
  apply Nat.lt_of_not_ge
  intro e
  have := a.mp e
  unfold j at *
  omega
end Beacons
end
end TreeColors

/- ColorOpenPrice -/
namespace TreeColors
noncomputable section
namespace Beacons
open Ramsey Machine Scan OpenSet Expr PlotScale

def probe (v : Expr) := call zero (inc y) (call v zero v)

def tall (p e v : Expr) : Box := ⟨p,e,Bid.proc,probe v⟩

theorem base {n} (h : 256 ≤ n) : n < Machine.best n :=
  Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
end Beacons
end
end TreeColors

/- ColorSignals -/
namespace TreeColors
noncomputable section
namespace Signals
open Machine Scan Expr

def replace (t : Expr) : Expr → Expr
  | zero => zero
  | x => x
  | y => t
  | z => z
  | inc a => inc (replace t a)
  | dec a => dec (replace t a)
  | mul a b => mul (replace t a) (replace t b)
  | test a b c => test (replace t a) (replace t b) (replace t c)
  | call a b c => call (replace t a) (replace t b) (replace t c)

theorem replaceRun {p t a b c v} (g : Eval p t a b c v) (e r) :
    Eval p (replace t e) a b c r ↔ Eval p e a v c r := by
  induction e generalizing r with
  | zero | x | z =>
    simp only [replace]
    constructor <;> intro u <;> cases u <;> constructor
  | y =>
    constructor
    · intro u
      rw [replace] at u
      rw [Machine.unique u g]
      exact .vy
    intro u
    cases u
    exact g
  | inc e ih =>
    constructor
    · intro u;cases u with | up w => exact .up ((ih _).mp w)
    intro u;cases u with | up w => exact .up ((ih _).mpr w)
  | dec e ih =>
    constructor
    · intro u;cases u with | down w => exact .down ((ih _).mp w)
    intro u;cases u with | down w => exact .down ((ih _).mpr w)
  | mul e f i j =>
    constructor
    · intro u;cases u with | product v w => exact .product ((i _).mp v) ((j _).mp w)
    intro u;cases u with | product v w => exact .product ((i _).mpr v) ((j _).mpr w)
  | test e f g i j k =>
    constructor
    · intro u
      cases u with
      | yes v w => exact .yes ((i _).mp v) ((j _).mp w)
      | no v w => exact .no ((i _).mp v) ((k _).mp w)
    intro u
    cases u with
    | yes v w => exact .yes ((i _).mpr v) ((j _).mpr w)
    | no v w => exact .no ((i _).mpr v) ((k _).mpr w)
  | call e f g i j k =>
    constructor
    · intro u
      cases u with
      | run v w x z => exact .run ((i _).mp v) ((j _).mp w) ((k _).mp x) z
    intro u
    cases u with
    | run v w x z => exact .run ((i _).mpr v) ((j _).mpr w) ((k _).mpr x) z

theorem freeze (e) : cost (replace zero e) = cost e := by
  induction e <;> simp_all [replace,cost]
end Signals
end
end TreeColors

/- ColorDeadlines -/
namespace TreeColors
noncomputable section
namespace Signals
open Machine Scan Expr PlotScale

theorem enough {n} (h : 256 ≤ n) (j) : n ≤ repeatOp Machine.best j n := by
  induction j with
  | zero => exact Nat.le_refl n
  | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt (Beacons.base (Nat.le_trans h ih)))

def depth (n) := repeatOp Machine.best (n+1) n
end Signals
end
end TreeColors

/- ColorBorel -/
namespace TreeColors
open Classical
noncomputable section
namespace Borels
open Blocks OpenSet

inductive Code : Event → Prop
  | basic {P} : openEvent P → Code P
  | neg {P} : Code P → Code (fun x => ¬ P x)
  | union {F : Nat → Event} : (∀ i, Code (F i)) → Code (fun x => ∃ i, F i x)
variable {U : Collection}

def join (a : Nat) (x : Rate) : Rate
  | 0 => a
  | i+1 => x i

def drop (k : Nat) (x : Rate) := fun i => x (k+i)

def cut (k : Nat) (x : Rate) (P : Event) : Event :=
  fun y => P (fun i => if i < k then x i else y (i-k))

theorem recover (k x P) : cut k x P (drop k x) = P x := by
  unfold cut
  congr 1
  funext i
  unfold drop
  split
  · rfl
  congr 1;omega

theorem start (x P) : cut 0 x P = P := by rfl

theorem next (k x P) : cut (k+1) x P = sectionAt (cut k x P) (x k) := by
  funext y
  change cut (k+1) x P y = cut k x P (join (x k) y)
  unfold cut
  congr 1
  funext i
  by_cases a : i < k
  · rw [ite_eq_left a,ite_eq_left (by omega : i < k+1)]
  by_cases b : i=k
  · subst i;simp [join]
  rw [ite_eq_right a,ite_eq_right (by omega : ¬i < k+1)]
  rw [show i-k = i-(k+1)+1 by omega]; rfl

theorem fix {k x y} (a : Agree k x y) (P) : cut k x P = cut k y P := by
  funext z
  unfold cut
  congr 1
  funext i
  split
  · exact a _ (by assumption)
  rfl

structure Rule (U : Collection) where
  menu : Nat → Rate → SetN
  wide : ∀ k x, U (menu k x)
  localAt : ∀ k x y, Agree k x y → menu k x = menu k y

def follows (s : Rule U) (x : Rate) := ∀ k, s.menu k x (x k)

def forces (U : Collection) (P : Event) :=
  ∃ s : Rule U, ∀ x, follows s x → P x

def idle (u : Ultra U) : Rule U where
  menu _ _ _ := True
  wide _ _ := u.all (fun _ => trivial)
  localAt _ _ _ _ := rfl

def guide (u : Ultra U) (P : Event) :=
  if a : forces U P then choose a else idle u

theorem wins (u : Ultra U) {P} (h : forces U P) {x} (a : follows (guide u P) x) :
    P x := by
  unfold guide at a
  rw [dite_eq_left h] at a
  exact choose_spec h _ a

theorem keep (u : Ultra U) (P : Event) (h : ¬forces U P) :
    U (fun a => ¬ forces U (sectionAt P a)) := by
  apply u.compl
  intro hit
  let s : Rule U := {
    menu := fun k x => match k with
      | 0 => fun a => forces U (sectionAt P a)
      | j+1 => (guide u (sectionAt P (x 0))).menu j (tail x)
    wide := by rintro (_|j) x;exact hit;exact Rule.wide _ _ _
    localAt := by
      rintro (_|j) x y e
      · rfl
      change (guide u (sectionAt P (x 0))).menu j (tail x) =
        (guide u (sectionAt P (y 0))).menu j (tail y)
      rw [e 0 (Nat.succ_pos _)]
      exact Rule.localAt _ _ _ _ (fun i a => e (i+1) (Nat.succ_lt_succ a)) }
  apply h
  refine ⟨s,fun x a => ?_⟩
  rw [← composePrefix P x]
  exact wins u (a 0 : forces U (sectionAt P (x 0))) (fun i => a (i+1))

def stay (u : Ultra U) (P : Event) : Rule U where
  menu k x a := ¬ forces U (cut k x P) → ¬ forces U (sectionAt (cut k x P) a)
  wide k x := by
    by_cases h : forces U (cut k x P)
    · exact u.all (fun _ v => False.elim (v h))
    exact u.up (keep u _ h) (fun _ v _ => v)
  localAt k x y h := by rw [fix h]

theorem avoid (u : Ultra U) {P x} (h : ¬ forces U P) (a : follows (stay u P) x)
    (k) : ¬ forces U (cut k x P) := by
  induction k with
  | zero => rwa [start]
  | succ k ih => rw [next];exact a k ih

def flip (P : Event) := fun x => ¬ P x

def many (F : Nat → Event) := fun x => ∃ i, F i x

def settled (U : Collection) (P : Event) := forces U P ∨ forces U (flip P)

theorem basic (u : Ultra U) {P} (v : openEvent P) : settled U P := by
  by_cases t : forces U P
  · exact Or.inl t
  refine Or.inr ⟨stay u P,?_⟩
  intro x a p
  obtain ⟨k,d⟩ := v _ p
  apply avoid u t a k
  exact ⟨idle u,fun y _ => d _ (fun _ h => (ite_eq_left h).symm)⟩

def demands (u : Ultra U) (F : Nat → Event) (k : Nat) (x : Rate) :=
  (List.range (k+1)).map fun j => (guide u (cut j x (flip (F j)))).menu (k-j) (drop j x)

def combine (u : Ultra U) (F : Nat → Event) : Rule U where
  menu k x := both ((stay u (many F)).menu k x) (Hit (demands u F k x))
  wide k x := by
    apply u.meet (Rule.wide _ _ _)
    apply u.hit
    intro p h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Rule.wide _ _ _
  localAt k x y h := by
    rw [Rule.localAt _ _ _ _ h]
    suffices a : demands u F k x = demands u F k y by rw [a]
    apply List.map_inj_left.mpr
    intro j e
    have := List.mem_range.mp e
    rw [fix (show Agree j x y from fun i l => h i (by omega))]
    exact Rule.localAt _ _ _ _ (fun i l => h (j+i) (by omega))

theorem union (u : Ultra U) {F : Nat → Event}
    (d : ∀ j k x, settled U (cut k x (F j))) : settled U (many F) := by
  by_cases q : forces U (many F)
  · exact Or.inl q
  refine Or.inr ⟨combine u F,?_⟩
  rintro x a ⟨j,p⟩
  have e : ¬ forces U (cut j x (F j)) := by
    rintro ⟨s,t⟩
    exact avoid u q (fun i => (a i).1) j ⟨s,fun y h => ⟨j,t y h⟩⟩
  have z : forces U (cut j x (flip (F j))) := (d j j x).resolve_left e
  have r : follows (guide u (cut j x (flip (F j)))) (drop j x) := by
    intro i
    have g := (a (j+i)).2
    have b := g _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
    rw [Nat.add_sub_cancel_left] at b
    exact b
  have h := wins u z r
  rw [recover] at h
  exact h p

def preserves (f : Rate → Rate) := ∀ k x y, Agree k x y → Agree k (f x) (f y)

theorem allCodes (u : Ultra U) {P} (v : Code P) (f) (h : preserves f) :
    settled U (fun x => P (f x)) := by
  induction v generalizing f with
  | basic a =>
    apply basic u
    intro x w
    obtain ⟨k,b⟩ := a (f x) w
    exact ⟨k,fun y r => b _ (h _ _ _ r)⟩
  | neg _ ih =>
    rcases ih f h with q|q
    · obtain ⟨s,t⟩ := q
      exact Or.inr ⟨s,fun x a p => p (t x a)⟩
    exact Or.inl q
  | @union F _ ih =>
    apply union u (F:=fun j x => F j (f x))
    intro j k x
    apply ih j (fun y => f (fun i => if i < k then x i else y (i-k)))
    intro l y z a
    apply h
    intro i g
    dsimp only
    split
    · rfl
    exact a _ (by omega)

def offer (s : Rule U) := s.menu 0 id

def advance (s : Rule U) (a : Nat) : Rule U where
  menu k x := s.menu (k+1) (join a x)
  wide _ _ := s.wide _ _
  localAt k x y h := by
    apply s.localAt
    rintro (_|j) l
    · rfl
    exact h _ (by omega)

theorem respects {x s} (z : ∀ k, obey (offer (U:=U)) advance k s x) :
    follows s x := by
  intro k
  induction k generalizing s x with
  | zero =>
    rw [s.localAt 0 x id (by intro i a;omega)]
    exact (z 1).1
  | succ k ih =>
    have t := ih (x:=tail x) (s:=advance s (x 0)) (fun l => (z (l+1)).2)
    change s.menu (k+1) (join (x 0) (tail x)) (x (k+1)) at t
    rw [show join (x 0) (tail x) = x by funext i;cases i <;> rfl] at t
    exact t

theorem ramsey (tests : List Event) (h : ∀ P ∈ tests, Code P) :
    ∃ f, Increases f ∧ ∀ P ∈ tests, same P f := by
  obtain ⟨U,u,_⟩ := idempotent
  let plan (P : Event) := if forces U P then guide u P else guide u (flip P)
  obtain ⟨f,g,v⟩ := fusion u offer advance (fun a => a.wide _ _) (tests.map plan)
  refine ⟨f,g,?_⟩
  intro P p
  have good (x) (a : Increases x) : follows (plan P) (f ∘ x) :=
    respects (v x a _ (List.mem_map.mpr ⟨P,p,rfl⟩))
  have d : settled U P := allCodes u (h P p) id (fun _ _ _ a => a)
  intro x y a b
  have l := good x a
  have r := good y b
  unfold plan at l r
  by_cases z : forces U P
  · rw [ite_eq_left z] at l r
    exact ⟨fun _ => wins u z r,fun _ => wins u z l⟩
  rw [ite_eq_right z] at l r
  have w := d.resolve_left z
  exact ⟨fun m => False.elim (wins u w l m),fun m => False.elim (wins u w r m)⟩
end Borels
end
end TreeColors

/- ColorEcho -/
namespace TreeColors
open Classical
noncomputable section
namespace Echo
open Machine Scan OpenSet

def visit : Nat → (Nat → Prop) → Rate → Prop
  | 0,P,_ => P 0
  | k+1,P,x => ∀ b, ∃ j, b ≤ j ∧ visit k (fun t => P (x (j+2)+t)) x

def test (O : Rate) (n : Nat) (b : Box) (x : Rate) :=
  visit n (fun t => ∃ r, Eval b.p b.e n (x 0) 0 r ∧
    Eval b.q b.d (O r) (x 1) t 0) x

def valid (O n) (f : Rate) :=
  Increases f ∧ ∀ b, Size n b → same (test O n b) f

def least (O n) := minimum (fun k => ∃ f, valid O n f ∧ f 1 = k)

def series : Nat → Rate
  | 0 => id
  | j+1 => least (series j)

def result (n : Nat) := series (n+1) n
end Echo
namespace Echo
open Machine Scan OpenSet Borels

theorem every {F : Nat → Event} (u : ∀ i, Code (F i)) : Code (fun x => ∀ i, F i x) := by
  have a := Code.neg (Code.union (F:=fun i x => ¬F i x) (fun i => Code.neg (u i)))
  simpa using a

theorem measurable (k : Nat) (P : Rate → Nat → Prop)
    (h : ∃ r, ∀ x y, Agree r x y → ∀ t, P x t = P y t) :
    Code (fun x => visit k (P x) x) := by
  induction k generalizing P with
  | zero =>
    obtain ⟨r,u⟩ := h
    exact Code.basic (fun x a => ⟨r,fun y g => Eq.mp (u x y g 0) a⟩)
  | succ k ih =>
    obtain ⟨r,u⟩ := h
    simp only [visit]
    apply every
    intro b
    apply Code.union
    intro j
    by_cases e : b ≤ j
    · simp only [e,true_and]
      apply ih (fun x t => P x (x (j+2)+t))
      refine ⟨r+j+3,?_⟩
      intro x y a t
      rw [a (j+2) (by omega),u x y (fun i w => a i (by omega))]
    simp only [e,false_and]
    exact Code.basic (fun _ z => False.elim z)

theorem coded (O n b) : Code (test O n b) := by
  unfold test
  apply measurable
  refine ⟨2,?_⟩
  intro x y p t
  rw [p 0 (by decide),p 1 (by decide)]

theorem chosen (O n) : ∃ f, valid O n f ∧ f 1 = least O n := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  have tests (b) (s : Size n b) : test O n b ∈ boxes.map (test O n) := by
    obtain ⟨u,v⟩ := s
    refine List.mem_map.mpr ⟨b,?_,rfl⟩
    exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
        ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩
  obtain ⟨x,p,t⟩ := Borels.ramsey (boxes.map (test O n)) (by
    intro P q
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp q
    exact coded O n b)
  have u : valid O n x := ⟨p,fun b s => t _ (tests b s)⟩
  exact (minimumSpec (P:=fun k => ∃ f, valid O n f ∧ f 1=k) ⟨_,x,u,rfl⟩).1

theorem always (k x P) (q : Prop) (h : ∀ t, P t ↔ q) : visit k P x ↔ q := by
  induction k generalizing P with
  | zero => exact h 0
  | succ k ih =>
    constructor
    · intro a
      obtain ⟨j,_,b⟩ := a 0
      exact (ih _ (fun t => h (x (j+2)+t))).mp b
    exact fun a b => ⟨b,Nat.le_refl _,(ih _ (fun t => h (x (b+2)+t))).mpr a⟩
open Expr Signals PlotScale

theorem jump {n} (h : 256 ≤ n) (O : Rate) (a : 4 ≤ O (Machine.best n)) :
    Stair.layer 1 (O (Machine.best n)) < least O n := by
  obtain ⟨p,e,l,s⟩ := (bestSpec (by omega : 2 ≤ n)).1
  obtain ⟨f,v,w⟩ := chosen O n
  have z : Size n (Beacons.tall p (replace zero e) x) := by
    constructor
    · simpa only [Beacons.tall,freeze] using l
    · exact Nat.le_trans (by decide +kernel : cost Bid.proc + cost (Beacons.probe x) ≤ 256) h
  have q := v.2 _ z
  have r : test O n (Beacons.tall p (replace zero e) x) =
      fun y => y 1 ≤ Stair.layer 1 (O (Machine.best n)) := by
    funext y
    apply propext
    unfold test
    apply always
    intro t
    have u : Eval p (replace zero e) n (y 0) 0 (Machine.best n) := (replaceRun .lit e _).mpr s
    have g : Eval Bid.proc (Beacons.probe x) (O (Machine.best n)) (y 1) t
        (y 1-Stair.layer 1 (O (Machine.best n))) :=
      .run .lit (.up .vy) (.run .vx .lit .vx (Bid.outer a _)) (Bid.sub _ _)
    constructor
    · rintro ⟨b,c,d⟩
      obtain rfl := Machine.unique c u
      exact Nat.le_of_sub_eq_zero (Machine.unique g d)
    intro m
    rw [Nat.sub_eq_zero_of_le m] at g
    exact ⟨_,u,g⟩
  rw [r] at q
  rw [← w]
  exact Beacons.forced v.1 (fun _ => Stair.layer 1 (O (Machine.best n))) q 0

theorem dominating {n} (h : 256 ≤ n) (j) :
    repeatOp (Stair.layer 1) j (repeatOp Machine.best j n) ≤ series j n := by
  induction j generalizing n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have b := Beacons.base h
    have z : 256 ≤ Machine.best n := by omega
    have k := ih z
    have g := enough z j
    have e := Stair.iterUp (Stair.grows 1) (Nat.le_trans (by omega : 4 ≤ Machine.best n) g) j
    have v : 4 ≤ series j (Machine.best n) := by omega
    rw [Vectors.turn Machine.best,repeatOp]
    exact Nat.le_trans (Stair.mono 1 _ _ (by omega) k) (Nat.le_of_lt (jump h (series j) v))

def depthMax (n) := repeatOp (Stair.layer 1) n (Signals.depth n)

theorem deep {n} (h : 256 ≤ n) : Signals.depth n < depthMax n := by
  have a : n ≤ Signals.depth n := enough h _
  have b := Stair.iterUp (Stair.grows 1) (by omega : 4 ≤ Signals.depth n) n
  unfold depthMax;omega

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (depthMax n) n < result n := by
  have b := Beacons.base h
  have z : 256 ≤ Machine.best n := by omega
  have a : n ≤ Signals.depth n := enough h _
  have g := deep h
  have l : depthMax n ≤ series n (Machine.best n) := by
    rw [depthMax,Signals.depth,Vectors.turn]
    exact dominating z n
  exact Nat.lt_of_le_of_lt (iterMono (by omega) (by omega) _)
    (Nat.lt_of_le_of_lt (Stair.mono 1 (depthMax n) _ (by omega) l)
      (jump h (series n) (by omega)))
end Echo
end
end TreeColors

/- ColorArrowRows -/
namespace TreeColors
noncomputable section
namespace ArrowRows
open PlotScale

def F (x) := repeatOp unit x x

def Q (x) := repeatOp unit (unit x) x

def Z (x) := repeatOp Q (x+1) x

def Y (x) := repeatOp F x (Z x)

def step (k : Rate) (x : Nat) := repeatOp unit (k x) x

def fits (x n : Nat) := 256 ≤ x ∧ x ≤ n

def shadows (g a : Rate) :=
  ∀ {x n}, fits x n → g x ≤ a n

theorem reps {x n j k} (w : fits x n) (l : j ≤ k) :
    repeatOp unit j x ≤ repeatOp unit k n :=
  Calculus.repeatBound (Stair.mono 0) (fun _ h => Nat.le_of_lt (rise h))
    (Nat.le_trans (by decide) w.1) w.2 l

theorem arrow : shadows unit unit :=
  fun h => monotone (Nat.le_trans (by decide) h.1) h.2

theorem program : shadows Q Machine.best := by
  intro x n w
  have h := Nat.le_trans w.1 w.2
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt (reps w (arrow w)) (Machine.lower (by omega)))

theorem folds {g a : Rate} (w : shadows g a) (p : ∀ x, 256 ≤ x → x ≤ g x)
    {x y} (h : fits x y) (i : Nat) :
    fits (repeatOp g i x) (repeatOp a i y) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ⟨Nat.le_trans ih.1 (p _ ih.1), w ih⟩

theorem towards (x) (h : 256 ≤ x) : x ≤ Q x :=
  Nat.le_trans (Nat.le_add_right _ _)
    (Stair.iterUp (Stair.grows 0) (by omega : 4 ≤ x) (unit x))

theorem programs : shadows Z Signals.depth := by
  intro x n h
  have g := folds program towards h (x+1)
  have a (j : Nat) : 256 ≤ repeatOp Machine.best j n :=
    Nat.le_trans (Nat.le_trans h.1 h.2) (Signals.enough (Nat.le_trans h.1 h.2) _)
  have e : x+1 ≤ n+1 := Nat.succ_le_succ h.2
  unfold Z Signals.depth
  apply Nat.le_trans g.2
  generalize n+1 = b at e ⊢
  induction e with
  | refl => exact Nat.le_refl _
  | @step i _ ih => exact Nat.le_trans ih (Nat.le_of_lt (Beacons.base (a i)))

theorem deep : shadows Y Echo.depthMax := by
  intro x n h
  have z := folds program towards h (x+1)
  exact Calculus.repeatBound (Stair.mono 1) (fun _ l => Nat.le_of_lt (Stair.grows 1 _ l))
    (Nat.le_trans (by decide) z.1) (programs h) h.2
end ArrowRows
end
end TreeColors

/- ColorTurns -/
namespace TreeColors
noncomputable section
namespace CircuitTowers
open Rewrite

inductive Peg where
  | red | blue | gold
deriving DecidableEq
open Peg

def next : Peg → Peg
  | red => blue
  | blue => gold
  | gold => red

def back (a) := next (next a)

def stack (a : Peg) (d : Nat) := List.replicate d a

inductive Move : List Peg → List Peg → Prop
  | small {x y} (a : Peg) : Move x y → Move (a::x) (a::y)
  | turn (a : Peg) (d : Nat) :
      Move (a::stack (back a) d) (next a::stack (back a) d)

def distance (x : List Peg) (g : Peg) :=
  minimum (fun k => Path Move k x (stack g x.length))

def moves (n) := distance (stack red (Echo.result n)) gold
end CircuitTowers
namespace CircuitTowers
open Rewrite Peg

def lengths : Nat → Nat × Nat
  | 0 => (0,0)
  | d+1 =>
    let (u,v) := lengths d
    (2*v+1,2*v+u+2)

def cost : List Peg → Peg → Nat
  | [],_ => 0
  | a::l,g =>
    if g=a then cost l g else
      let (u,v) := lengths l.length
      cost l (back a) + 1 + v + (if g=next a then 0 else u+1)

theorem shape (a d) : (stack a d).length = d := List.length_replicate

theorem push (a d) : stack a (d+1) = a::stack a d := List.replicate_succ

theorem costFull (d a) :
    cost (stack a d) a = 0 ∧
    cost (stack a d) (next a) = (lengths d).1 ∧
    cost (stack a d) (back a) = (lengths d).2 := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ d ih =>
    rw [push]
    have p : next a ≠ a := by cases a <;> decide
    have q : back a ≠ next a := by cases a <;> decide
    have r : back a ≠ a := by cases a <;> decide
    simp only [cost,shape,p,q,r,ite_true,ite_false,ih.1,ih.2.2,lengths]
    exact ⟨trivial,by omega,by omega⟩

theorem size {x y} (h : Move x y) : x.length = y.length := by
  induction h with
  | small _ _ ih => simp [ih]
  | turn => rfl

theorem drop {x y} (h : Move x y) (g : Peg) : cost x g ≤ cost y g+1 := by
  induction h generalizing g with
  | @small x y a h ih =>
    have b := ih (back a)
    have c := ih g
    simp only [cost,size h]
    split <;> omega
  | turn a d =>
    have u := (costFull d (back a))
    have v : next (back a) = a := by cases a <;> rfl
    rw [v] at u
    cases a <;> cases g <;>
      simp only [cost,shape,back,next,reduceCtorEq,ite_true,ite_false] at * <;> omega

theorem lowerCost {x y k} (h : Path Move k x y) (g) : cost x g ≤ k + cost y g := by
  induction h with
  | stay => simp
  | via e _ ih => have := drop e g;omega

theorem lift {x y k} (a) (h : Path Move k x y) : Path Move k (a::x) (a::y) := by
  induction h with
  | stay => exact .stay
  | via e _ ih => exact .via (.small _ e) ih

theorem attain (d : Nat) (x : List Peg) (s : x.length = d) (g) :
    Path Move (cost x g) x (stack g d) := by
  induction d generalizing x g with
  | zero =>
    have := List.eq_nil_of_length_eq_zero s
    subst x;exact .stay
  | succ d ih =>
    cases x with
    | nil => simp at s
    | cons a x =>
      have t : x.length = d := Nat.succ.inj s
      rw [push,cost,t]
      by_cases h : g = a
      · subst g;rw [ite_eq_left rfl];exact lift _ (ih _ t _)
      rw [ite_eq_right h]
      have p := lift a (ih x t (back a))
      have b := chain p (Path.via (Move.turn a d) .stay)
      have across (i) : Path Move (lengths d).2 (stack i d) (stack (back i) d) := by
        rw [← (costFull d i).2.2]
        exact ih _ (shape _ _) _
      have one (i) : Path Move (lengths d).1 (stack i d) (stack (next i) d) := by
        rw [← (costFull d i).2.1]
        exact ih _ (shape _ _) _
      have v : next (back a) = a := by cases a <;> rfl
      by_cases z : g = next a
      · subst g
        have u := chain b (lift (next a) (across (back a)))
        rw [show back (back a) = next a by cases a <;> rfl] at u
        simp only [ite_true,Nat.add_zero]; exact u
      have e : g = back a := by clear ih p b across one; cases a <;> cases g <;> simp_all [next,back]
      have w : Path Move (cost x (back a)+1+(lengths d).1)
          (a::x) (next a::stack a d) := by
        have u := chain b (lift (next a) (one (back a)))
        rw [v] at u
        exact u
      have y := Move.turn (next a) d
      rw [show back (next a) = a by cases a <;> rfl] at y
      have r := chain w (Path.via y (lift (back a) (across a)))
      simp only [z,ite_false]
      rw [e]
      rw [show cost x (back a)+1+(lengths d).2+((lengths d).1+1) =
          cost x (back a)+1+(lengths d).1+((lengths d).2+1) by omega]
      exact r

theorem optimal (x g) : distance x g = cost x g := by
  obtain ⟨p,v⟩ := minimumSpec (P:=fun k => Path Move k x (stack g x.length))
    ⟨_,attain x.length x rfl g⟩
  have u := lowerCost p g
  rw [(costFull x.length g).1,Nat.add_zero] at u
  exact Nat.le_antisymm (v _ (attain _ _ rfl _)) u

theorem standard (d) : distance (stack red d) gold = (lengths d).2 := by
  rw [optimal]
  exact (costFull d red).2.2

theorem many (d) : d ≤ (lengths d).2 := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => simp only [lengths];omega

theorem lower {n} (h : 256 ≤ n) :
    repeatOp PlotScale.unit (Echo.depthMax n) n < moves n := by
  rw [moves,standard]
  exact Nat.lt_of_lt_of_le (Echo.lower h) (many _)
end CircuitTowers
end
end TreeColors

/- ColorDesk -/
namespace TreeColors
namespace Desk

inductive Cmd where
  | reset | ask | inc | dec | dup | del | swap | sub
  | seq (p q : Cmd)
  | call (p : Cmd)
  | loop (p : Cmd)
deriving DecidableEq
open Cmd

def depth : Cmd → Nat
  | seq p q => max (depth p) (depth q) + 1
  | call p | loop p => depth p + 1
  | _ => 1

def pool : Nat → List Cmd
  | 0 => []
  | k+1 =>
    let l := pool k
    [reset,ask,inc,dec,dup,del,swap,sub] ++
      (l.map call ++ l.map loop) ++ l.flatMap (fun p => l.map (seq p))

theorem covers {p : Cmd} {k} (h : depth p ≤ k) : p ∈ pool k := by
  induction k generalizing p with
  | zero => cases p <;> simp [depth] at h
  | succ k ih =>
    simp only [pool,List.mem_append,List.mem_map,List.mem_flatMap]
    cases p with
    | seq p q =>
      simp only [depth] at h
      exact .inr ⟨p,ih (by omega),q,ih (by omega),rfl⟩
    | call p =>
      exact .inl (.inr (.inl ⟨p,ih (Nat.le_of_succ_le_succ h),rfl⟩))
    | loop p =>
      exact .inl (.inr (.inr ⟨p,ih (Nat.le_of_succ_le_succ h),rfl⟩))
    | _ => simp

abbrev Stack := List Nat

inductive Run (f : Rate) : Cmd → Stack → Stack → Prop where
  | reset {s} : Run f .reset s [0]
  | ask {x s} : Run f .ask (x::s) (f x::s)
  | inc {x s} : Run f .inc (x::s) ((x+1)::s)
  | dec {x s} : Run f .dec (x::s) ((x-1)::s)
  | dup {x s} : Run f .dup (x::s) (x::x::s)
  | del {x s} : Run f .del (x::s) s
  | swap {x y s} : Run f .swap (x::y::s) (y::x::s)
  | sub {x y s} : Run f .sub (x::y::s) ((y-x)::s)
  | seq {p q a b c} : Run f p a b → Run f q b c → Run f (.seq p q) a c
  | call {p a b s} : Run f p [a] [b] → Run f (.call p) (a::s) (b::s)
  | done {p s} : Run f (.loop p) (0::s) (0::s)
  | more {p a s b c} : Run f p ((a+1)::s) b → Run f (.loop p) b c →
      Run f (.loop p) ((a+1)::s) c

theorem unique {f p s t} (h : Run f p s t) : ∀ {u}, Run f p s u → t = u := by
  induction h with
  | reset | ask | inc | dec | dup | del | swap | sub | done => intro u w;cases w;rfl
  | seq _ _ ih jh =>
    intro u w
    cases w with
    | seq e d => cases ih e; exact jh d
  | call _ ih =>
    intro u w
    cases w with
    | call e => cases ih e;rfl
  | more _ _ ih jh =>
    intro u w
    cases w with
    | more e d => cases ih e;exact jh d

def Solves (f : Rate) (p : Cmd) (x v : Nat) := Run f p [x] [v]

def Escapes (g f : Rate) :=
  ∀ {n}, 256 ≤ n → ∀ {p v}, depth p ≤ n → Solves f p n v → v < g n
end Desk
end TreeColors

/- ColorTrials -/
namespace TreeColors
noncomputable section
namespace Trials
open Desk Cmd

def answers (f : Rate) (n : Nat) (p : Cmd) (i : Nat) :=
  ∃ v, Run f p [n,i] [v] ∧ 0 < v

def testable (f : Rate) (n : Nat) (p : Cmd) :=
  depth p ≤ 2*n ∧ ∀ i, ∃ v, Run f p [n,i] [v]

def enough (f : Rate) (n k : Nat) :=
  ∀ p q, testable f n p → testable f n q →
    (∀ i, i < k → (answers f n p i ↔ answers f n q i)) →
    ∀ i, answers f n p i ↔ answers f n q i

def length (f n) := minimum (enough f n)

def run := length CircuitTowers.moves
end Trials
namespace Trials
open Desk Cmd

theorem uniform {α : Type} (l : List α) (P : α → Nat → Prop) :
    ∃ k, ∀ a ∈ l, (∀ i, i < k → P a i) → ∀ i, P a i := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,u⟩ := ih
    by_cases h : ∀ i, P x i
    · refine ⟨k,?_⟩
      intro a e g
      rcases List.mem_cons.mp e with rfl|e
      · exact h
      exact u a e g
    obtain ⟨j,v⟩ := Classical.not_forall.mp h
    refine ⟨k+j+1,?_⟩
    intro a e g
    rcases List.mem_cons.mp e with rfl|e
    · exact False.elim (v (g j (by omega)))
    exact u a e (fun i w => g i (by omega))

theorem exactLength (f n) :
    enough f n (length f n) ∧ ∀ k, enough f n k → length f n ≤ k := by
  apply minimumSpec
  let l := pool (2*n)
  obtain ⟨k,h⟩ := uniform (l.flatMap (fun p => l.map (Prod.mk p)))
    (fun a i => answers f n a.1 i ↔ answers f n a.2 i)
  refine ⟨k,fun p q u v => h (p,q) ?_⟩
  exact List.mem_flatMap.mpr ⟨p,covers u.1,List.mem_map.mpr ⟨q,covers v.1,rfl⟩⟩

theorem positive {f p n i v} (u : Run f p [n,i] [v]) :
    answers f n p i ↔ 0 < v := by
  constructor
  · rintro ⟨w,t,a⟩
    have e : w = v := (List.cons.inj (unique t u)).1
    exact e ▸ a
  exact fun a => ⟨v,u,a⟩

theorem delayed {f p n v} (u : Solves f p n v) (i) :
    Run f (seq (call p) sub) [n,i] [i-v] := .seq (.call u) .sub

theorem strict (f : Rate) : Escapes (length f) f := by
  intro n h p v d u
  have a : testable f n (seq (call p) sub) :=
    ⟨by simp only [depth]; omega,fun i => ⟨_,delayed u i⟩⟩
  have b : testable f n reset := ⟨by change 1 ≤ 2*n; omega,fun _ => ⟨0,.reset⟩⟩
  have g (i) : (answers f n (seq (call p) sub) i ↔ answers f n reset i) ↔ i ≤ v := by
    rw [positive (delayed u i),positive (.reset : Run f reset [n,i] [0])]
    omega
  apply Nat.lt_of_not_ge
  intro l
  have e := (exactLength f n).1 _ _ a b (fun i t => (g i).mpr (by omega)) (v+1)
  exact Nat.lt_irrefl _ ((g _).mp e)
end Trials
end
end TreeColors

/- ColorAltitude -/
namespace TreeColors
noncomputable section
namespace Altitude
open PlotScale ArrowRows

def Fast (f : Rate) := ∀ x, 4 ≤ x → x < f x

def Regular (f : Rate) := Fast f ∧ Calculus.Bounds f f

theorem repeats {f g : Rate} (h : Fast f) (m : Calculus.Bounds f g)
    {i j x y} (l : 4 ≤ x) (b : x ≤ y) (e : i ≤ j) :
    repeatOp f i x ≤ repeatOp g j y :=
  Calculus.repeatBound m (fun _ w => Nat.le_of_lt (h _ w)) l b e

theorem base : Regular Y := by
  have u : Fast unit := fun _ h => rise h
  have q : Regular Q := by
    constructor
    · intro x h
      exact steps h (Nat.lt_trans (by omega : 0 < x) (rise h))
    exact fun _ _ h l => repeats u (Stair.mono 0) h l (monotone h l)
  have z : Fast Z := fun x h => Nat.lt_of_lt_of_le (by omega : x < x+(x+1))
    (Stair.iterUp q.1 h (x+1))
  constructor
  · intro x h
    have a := z x h
    exact Nat.lt_of_lt_of_le (by omega : x < Z x + x)
      (Stair.iterUp (Stair.grows 1) (by omega : 4 ≤ Z x) x)
  intro x y h l
  have := z x h
  exact repeats (Stair.grows 1) (Stair.mono 1) (by omega : 4 ≤ Z x)
    (repeats q.1 q.2 h l (Nat.succ_le_succ l)) l

def tier (f : Rate) : Nat → Rate
  | 0 => f
  | k+1 => fun x => repeatOp (tier f k) x x

def scale : Nat → Rate
  | 0 => Y
  | d+1 => fun x => tier (scale d) (x/8) x

theorem tiers {f} (a : Regular f) (r) : Regular (tier f r) := by
  induction r with
  | zero => exact a
  | succ r ih =>
    constructor
    · intro x h
      exact Nat.lt_of_lt_of_le (by omega : x < x+x) (Stair.iterUp ih.1 h x)
    exact fun _ _ h l => repeats ih.1 ih.2 h l l

theorem strictTier {f} (a : Regular f) (r) {x} (h : 4 ≤ x) :
    tier f r x < tier f (r+1) x := by
  have v := (tiers a r).1 x h
  have b := Stair.iterUp (tiers a r).1 (by omega : 4 ≤ tier f r x) (x-1)
  change tier f r x < repeatOp (tier f r) x x
  conv => rhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ x)]
  rw [Vectors.turn]
  omega

theorem up {f} (a : Regular f) {x i j} (h : 4 ≤ x) (s : i ≤ j) :
    tier f i x ≤ tier f j x := by
  induction s with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (strictTier a j h))

theorem regular (d) : Regular (scale d) := by
  induction d with
  | zero => exact base
  | succ d ih =>
    refine ⟨fun x h => (tiers ih (x/8)).1 x h,?_⟩
    intro x y h l
    exact Nat.le_trans (up ih h (by omega : x/8 ≤ y/8)) ((tiers ih _).2 _ _ h l)

theorem scaleRises (d) {x} (h : 256 ≤ x) :
    scale d x < scale (d+1) x :=
  Nat.lt_of_lt_of_le (strictTier (regular d) 0 (by omega : 4 ≤ x))
    (up (regular d) (by omega : 4 ≤ x) (by omega : 1 ≤ x/8))

theorem shadowsAt (d) : shadows (scale d) (scale d) :=
  fun w => (regular d).2 _ _ (Nat.le_trans (by decide) w.1) w.2

def Clears (d : Nat) (g : Rate) := ∀ {n}, 256 ≤ n → step (scale d) n < g n

theorem start : Clears 0 CircuitTowers.moves := by
  intro n h
  exact Nat.lt_of_le_of_lt (reps ⟨h,Nat.le_refl _⟩ (deep ⟨h,Nat.le_refl _⟩))
    (CircuitTowers.lower h)
end Altitude
end
end TreeColors

/- ColorAscent -/
namespace TreeColors
noncomputable section
namespace Desk
open Cmd Altitude

def body (p : Cmd) := seq (seq dec swap) (seq (call p) swap)

def raise (p : Cmd) := seq dup (seq (loop (body p)) del)

def nested : Nat → Cmd
  | 0 => ask
  | r+1 => raise (nested r)

theorem raised (p) : depth (raise p) ≤ depth p + 6 := by
  simp only [raise,body,depth]
  omega

theorem short (r) : depth (nested r) ≤ 6*r+1 := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    have t := raised (nested r)
    rw [nested]
    omega

theorem cycling {f p g} (s : ∀ i, Solves f p i (g i)) (i x : Nat) :
    Run f (loop (body p)) [i,x] [0,repeatOp g i x] := by
  induction i generalizing x with
  | zero => exact .done
  | succ i ih =>
    rw [Vectors.turn]
    exact .more (.seq (.seq .dec .swap) (.seq (.call (s x)) .swap)) (ih (g x))

theorem realizes (f : Rate) (r x : Nat) :
    Solves f (nested r) x (tier f r x) := by
  induction r generalizing x with
  | zero => exact .ask
  | succ r ih => exact .seq .dup (.seq (cycling ih x x) .del)

theorem over {g f} (u : Escapes g f) {x r} (h : 256 ≤ x) (a : 6*r+2 ≤ x) :
    f (tier f r x) < g x := by
  have b := short r
  exact u h (p:=seq (nested r) ask) (by simp only [depth];omega)
    (.seq (realizes f r x) .ask)
end Desk
namespace Altitude
open ArrowRows PlotScale

theorem high {f d} (c : Clears d f) {n} (h : 256 ≤ n) :
    scale d n < f n := by
  have z := Stair.iterUp (Stair.grows 0) (Nat.le_trans (by decide) h : 4 ≤ n) (scale d n)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) z) (c h)

theorem climbTier {d f} (c : Clears d f) (r) {x y} (h : fits x y) :
    tier (scale d) r x ≤ tier f r y := by
  induction r generalizing x y with
  | zero => exact Nat.le_trans (shadowsAt d h) (Nat.le_of_lt (high c (Nat.le_trans h.1 h.2)))
  | succ r ih =>
    have a := (tiers (regular d) r).1
    refine Nat.le_trans ((tiers (regular d) (r+1)).2 _ _ (Nat.le_trans (by decide) h.1) h.2) ?_
    have z : fits y y := ⟨Nat.le_trans h.1 h.2,Nat.le_refl _⟩
    exact (folds (g:=tier (scale d) r) (a:=tier f r) (fun w => ih w)
      (fun i b => Nat.le_of_lt (a i (by omega))) z y).2

theorem advance {d f g} (c : Clears d f) (e : Desk.Escapes g f) : Clears (d+1) g := by
  intro n h
  have v : scale (d+1) n ≤ tier f (n/8) n := climbTier c _ ⟨h,Nat.le_refl _⟩
  have b := (regular (d+1)).1 n (by omega)
  have a := c (by omega : 256 ≤ tier f (n/8) n)
  have t := (regular d).1 _ (by omega : 4 ≤ tier f (n/8) n)
  have w : fits n (tier f (n/8) n) := ⟨h,by omega⟩
  exact Nat.lt_trans (Nat.lt_of_le_of_lt
    (reps w (by omega : scale (d+1) n ≤ scale d (tier f (n/8) n))) a)
    (Desk.over e h (by omega : 6*(n/8)+2 ≤ n))
end Altitude
end
end TreeColors

/- ColorGaps -/
namespace TreeColors
noncomputable section
namespace Altitude
open PlotScale ArrowRows

theorem levelOne : Clears 1 Trials.run := advance start (Trials.strict _)
end Altitude
end
end TreeColors

/- ColorClocks -/
namespace TreeColors
noncomputable section
namespace Desk

def Spectrum (f : Rate) (n v : Nat) :=
  ∃ p, depth p ≤ 2*n ∧ Solves f p n v

theorem bounded (f n) : ∃ b, ∀ v, Spectrum f n v → v ≤ b := by
  obtain ⟨b,h⟩ := Machine.boundOn (pool (2*n)) (fun p v => Solves f p n v)
    (fun _ _ _ a c => (List.cons.inj (unique a c)).1)
  exact ⟨b,fun _ ⟨p,d,u⟩ => h p (covers d) _ u⟩

theorem next {f n p v} (h : 256 ≤ n) (s : depth p ≤ n) (u : Solves f p n v) :
    Spectrum f n (v+1) :=
  ⟨.seq p .inc,by simp only [depth];omega,.seq u .inc⟩
end Desk
namespace Clocks
open Desk

def asks (f n d) := 0 < d ∧ Spectrum f n d

def displays (x : Rate) (d : Nat) :=
  ∃ b, ∃ decode : Rate, ∀ i, b ≤ i → decode (x i) = i % d

def serves (f n m) (x : Rate) :=
  (∀ i, x i < m) ∧
  (∀ i j, x i = x j → x (i+1) = x (j+1)) ∧
  ∀ d, asks f n d → displays x d

def price (f n) := minimum (fun m => ∃ x, serves f n m x)

def run := price Trials.run
end Clocks
namespace Clocks
open Desk

def common (f n k) := 0 < k ∧ ∀ d, asks f n d → d ∣ k

def lcm (f n) := minimum (common f n)

theorem least (f n) : common f n (lcm f n) ∧ ∀ k, common f n k → lcm f n ≤ k := by
  obtain ⟨b,u⟩ := bounded f n
  exact minimumSpec ⟨Ratio.fact b,Ratio.factPos b,fun d h => Ratio.divides h.1 (u d h.2)⟩

theorem cancel {a b d : Nat} (e : a % d = b % d) : d ∣ b - a := by
  obtain ⟨i,j,h⟩ := Nat.mod_eq_mod_iff.mp e
  have s : d ∣ i*d - j*d := Nat.dvd_sub (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)
  rwa [show i*d-j*d=b-a by omega] at s

theorem reversible {k} (a : 0 < k) (i j : Nat) :
    i % k = j % k ↔ (i+1) % k = (j+1) % k := by
  constructor
  · intro e
    rw [← Nat.mod_add_mod i k 1,← Nat.mod_add_mod j k 1,e]
  intro e
  have p (x : Nat) : (x+1+(k-1))%k = x%k := by
    rw [show x+1+(k-1)=x+k by omega,Nat.add_mod_right]
  rw [← p i,← p j,← Nat.mod_add_mod (i+1) k,← Nat.mod_add_mod (j+1) k,e]

theorem realize {f n k} (h : common f n k) : serves f n k (fun i => i%k) :=
  ⟨fun i => Nat.mod_lt i h.1,fun i j => (reversible h.1 i j).mp,
    fun d s => ⟨0,fun a => a%d,fun i _ => Nat.mod_mod_of_dvd i (h.2 d s)⟩⟩

theorem sync {f n m x} (a : serves f n m x) {i j} (e : x i = x j) (l : i < j) :
    common f n (j-i) := by
  have forward (t : Nat) : x (i+t) = x (j+t) := by
    induction t with
    | zero => exact e
    | succ t ih => exact a.2.1 _ _ ih
  refine ⟨by omega,?_⟩
  intro d p
  obtain ⟨t,g,q⟩ := a.2.2 d p
  have w : (i+t)%d=(j+t)%d := by
    rw [← q _ (by omega),← q _ (by omega),forward t]
  simpa only [Nat.add_sub_add_right] using cancel w

theorem lower {f n m x} (a : serves f n m x) : lcm f n ≤ m := by
  apply Incidence.capacity (x:=x) (y:=id)
  · exact fun i _ => ⟨_,a.1 i,rfl⟩
  intro i j h g e
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := (least f n).2 _ (sync a e l)
    omega
  · exact l
  have := (least f n).2 _ (sync a e.symm l)
  omega

theorem exactPrice (f n) : price f n = lcm f n := by
  have a := realize (least f n).1
  obtain ⟨⟨x,u⟩,v⟩ := minimumSpec (P:=fun m => ∃ x, serves f n m x) ⟨_,_,a⟩
  exact Nat.le_antisymm (v _ ⟨_,a⟩) (lower u)

theorem strict (f) : Escapes (price f) f := by
  intro n h p v s u
  rw [exactPrice]
  have a := (least f n).1
  exact Nat.le_of_dvd a.1 (a.2 (v+1) ⟨Nat.succ_pos _,Desk.next h s u⟩)
end Clocks

theorem Altitude.stage79 : Altitude.Clears 2 Clocks.run :=
  Altitude.advance Altitude.levelOne (Clocks.strict _)
end
end TreeColors

/- ColorHeaps -/
namespace TreeColors
namespace Heaps

def nim : List Nat → Nat
  | [] => 0
  | x::xs => x ^^^ nim xs

inductive Move : List Nat → List Nat → Prop where
  | first {x y : Nat} {l} : y < x → Move (x::l) (y::l)
  | rest {x a b} : Move a b → Move (x::a) (x::b)

theorem half (x y : Nat) : (x ^^^ y)/2 = x/2 ^^^ y/2 :=
  Nat.xor_div_two_pow (n:=1)

theorem parity (x y : Nat) : (x ^^^ y)%2 = (x+y)%2 := by
  rw [show (x ^^^ y)%2 = x%2 ^^^ y%2 from Nat.xor_mod_two_pow (n:=1),
    Nat.add_mod x y 2]
  rcases Nat.mod_two_eq_zero_or_one x with a|a <;>
    rcases Nat.mod_two_eq_zero_or_one y with b|b <;> rw [a,b] <;> decide

theorem small (x y : Nat) : x ^^^ y ≤ x+y := by
  by_cases h : x+y=0
  · rw [show x=0 by omega,show y=0 by omega];decide
  have a := small (x/2) (y/2)
  rw [← half] at a
  have b := parity x y
  omega
termination_by x+y
decreasing_by omega

theorem reduce (x y t : Nat) (h : t < x ^^^ y) :
    (t ^^^ y) < x ∨ (x ^^^ t) < y := by
  by_cases e : t/2 < (x ^^^ y)/2
  · rw [half] at e
    have g := reduce (x/2) (y/2) (t/2) e
    rw [← half,← half] at g
    omega
  have a := parity x y
  have v := half x y
  have b := parity t y
  have c := parity x t
  have tx : t/2 = x/2 ^^^ y/2 := by omega
  have p := half t y
  rw [tx,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at p
  have q := half x t
  rw [tx,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at q
  rw [Nat.add_mod x y 2] at a
  rw [Nat.add_mod t y 2] at b
  rw [Nat.add_mod x t 2] at c
  rcases Nat.mod_two_eq_zero_or_one x with dx|dx <;>
    rcases Nat.mod_two_eq_zero_or_one y with dy|dy <;> omega
termination_by x+y+t
decreasing_by have := small x y;omega

theorem changeNim {a b} (h : Move a b) : nim a ≠ nim b := by
  induction h with
  | @first x y l w =>
    intro z
    have e := congrArg (fun v => v ^^^ nim l) z
    simp only [nim,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e
    omega
  | @rest x a b _ ih =>
    intro z
    have e := congrArg (fun v => x ^^^ v) z
    simp only [nim,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at e
    exact ih e

theorem reach (a : List Nat) (t) (h : t < nim a) :
    ∃ b, Move a b ∧ nim b = t := by
  induction a generalizing t with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x l ih =>
    rcases reduce x (nim l) t h with e|e
    · exact ⟨_,.first e,by rw [nim,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]⟩
    obtain ⟨b,w,g⟩ := ih _ e
    exact ⟨_,.rest w,by rw [nim,g,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

theorem drops {a b} (h : Move a b) : b.sum < a.sum := by
  induction h with
  | first w => simpa only [List.sum_cons] using Nat.add_lt_add_right w _
  | rest _ ih => simpa only [List.sum_cons] using Nat.add_lt_add_left ih _

def loses (l : List Nat) : Prop := ∀ b, (h : Move l b) → ¬ loses b
termination_by l.sum
decreasing_by exact drops h

theorem bouton (l) : loses l ↔ nim l = 0 := by
  rw [loses]
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    obtain ⟨b,w,e⟩ := reach l 0 (Nat.pos_of_ne_zero g)
    exact h b w ((bouton b).2 e)
  intro h b w z
  exact changeNim w (h.trans ((bouton b).1 z).symm)
termination_by l.sum
decreasing_by all_goals exact drops w
end Heaps
end TreeColors

/- ColorBreakup -/
namespace TreeColors
noncomputable section
namespace Breakup
open Heaps Desk

def breaks (f : Rate) (n h : Nat) :=
  ∃ a b c, Spectrum f n (a+b+c) ∧ loses [h,a,b,c]

def cold (f : Rate) (n h : Nat) : Prop :=
  ¬breaks f n h ∧ ∀ j, (w : j < h) → ¬cold f n j
termination_by h

def balance (f n) := minimum (cold f n)

def run (n : Nat) := repeatOp balance n Clocks.run n

theorem same (h a b c : Nat) :
    loses [h,a,b,c] ↔ h = (a ^^^ b ^^^ c) := by
  rw [bouton]
  simp only [nim,Nat.xor_zero,Nat.xor_assoc]
  constructor
  · intro e
    have k := congrArg (fun t => h ^^^ t) e
    simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using k.symm
  intro e
  rw [e,Nat.xor_self]

theorem split (f n h) :
    breaks f n h ↔ ∃ v, Spectrum f n v ∧ h ≤ v ∧ h%2 = v%2 := by
  constructor
  · rintro ⟨a,b,c,s,e⟩
    rw [(same ..).mp e]
    refine ⟨_,s,Nat.le_trans (small _ _) (Nat.add_le_add_right (small _ _) _),?_⟩
    rw [parity,← Nat.mod_add_mod (a ^^^ b),parity,Nat.mod_add_mod]
  rintro ⟨v,s,l,p⟩
  let r := (v-h)/2
  have t : h+r+r=v := by unfold r; omega
  exact ⟨h,r,r,t.symm ▸ s,(same ..).mpr (by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero])⟩

def gap (f n) := minimum (fun h => ¬breaks f n h)

theorem missing (f n) : ¬breaks f n (gap f n) ∧ ∀ j, j < gap f n → breaks f n j := by
  obtain ⟨b,u⟩ := bounded f n
  have a : ∃ j, ¬breaks f n j := by
    refine ⟨b+1,fun e => ?_⟩
    obtain ⟨v,s,q,_⟩ := (split ..).mp e
    have := u v s
    omega
  have h := minimumSpec a
  exact ⟨h.1,fun j t => Classical.byContradiction (fun z => Nat.not_le_of_lt t (h.2 j z))⟩

theorem only (f n i) : cold f n i ↔ i = gap f n := by
  have a := missing f n
  have t : cold f n (gap f n) := by
    rw [cold]
    refine ⟨a.1,?_⟩
    intro j h r
    rw [cold] at r
    exact r.1 (a.2 _ h)
  constructor
  · intro e
    rw [cold] at e
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun l => e.2 _ l t))
      (Nat.le_of_not_gt (fun l => e.1 (a.2 _ l)))
  exact fun e => e.symm ▸ t

theorem exactBalance (f n) : balance f n = gap f n :=
  (only f n _).mp (minimumSpec (P:=cold f n) ⟨_,(only f n _).mpr rfl⟩).1

theorem strict (f) : Escapes (balance f) f := by
  intro n h p v w u
  rw [exactBalance]
  apply Nat.lt_of_not_ge
  intro l
  apply (missing f n).1
  apply (split ..).mpr
  by_cases b : gap f n % 2 = v % 2
  · exact ⟨v,⟨p,by omega,u⟩,l,b⟩
  exact ⟨v+1,Desk.next h w u,by omega,by omega⟩
end Breakup
end
end TreeColors

/- ColorSummit -/
namespace TreeColors
noncomputable section
namespace Summit
open Altitude ArrowRows PlotScale Desk

def At (x d : Nat) (f : Rate) := ∀ y, x ≤ y → step (scale d) y < f y

def Track (a f : Rate) := ∀ x, 256 ≤ x → At x (a x) f

def Lift (U : Operator) := ∀ f, Escapes (U f) f

theorem ordered {x i j} (h : 256 ≤ x) (l : i ≤ j) :
    scale i x ≤ scale j x := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (scaleRises k h))

theorem weaken {x i j f} (h : 256 ≤ x) (l : i ≤ j) (a : At x j f) : At x i f := by
  intro y q
  have w := Nat.le_trans h q
  exact Nat.lt_of_le_of_lt (reps ⟨w,Nat.le_refl _⟩ (ordered w l)) (a y q)

theorem limitVal {x d y f} (h : 256 ≤ x) (a : At x d f) (q : x ≤ y) :
    step (scale d) x < f y :=
  Nat.lt_of_le_of_lt (reps ⟨h,q⟩ (shadowsAt d ⟨h,q⟩)) (a y q)

theorem lower {x d y f} (h : 256 ≤ x) (a : At x d f) (q : x ≤ y) :
    scale d y < f y := by
  have z := Stair.iterUp (Stair.grows 0)
    (Nat.le_trans (by decide) (Nat.le_trans h q) : 4 ≤ y) (scale d y)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) z) (a y q)

theorem compare {x d f} (h : 256 ≤ x) (a : At x d f) (r) {t y} (j : x ≤ t) (l : t ≤ y) :
    tier (scale d) r t ≤ tier f r y := by
  induction r generalizing t y with
  | zero =>
    exact Nat.le_trans (shadowsAt d ⟨by omega,l⟩) (Nat.le_of_lt (lower h a (by omega)))
  | succ r ih =>
    have c := (tiers (regular d) r).1
    refine Nat.le_trans ((tiers (regular d) (r+1)).2 _ _ (by omega) l) ?_
    have k (i) : x ≤ repeatOp (tier (scale d) r) i y := Nat.le_trans (by omega : x ≤ y)
      (Nat.le_trans (Nat.le_add_right y i) (Stair.iterUp c (by omega : 4 ≤ y) i))
    have s (i) : repeatOp (tier (scale d) r) i y ≤ repeatOp (tier f r) i y := by
      induction i with
      | zero => exact Nat.le_refl _
      | succ i u => exact ih (k i) u
    exact s y

theorem next {x d f g} (h : 256 ≤ x) (a : At x d f) (e : Escapes g f) :
    At x (d+1) g := by
  intro y l
  have b : scale (d+1) y ≤ tier f (y/8) y := compare h a _ l (Nat.le_refl _)
  have t := (regular (d+1)).1 y (by omega)
  have q := (regular d).1 (tier f (y/8) y) (by omega)
  have w : fits y (tier f (y/8) y) := ⟨by omega,by omega⟩
  exact Nat.lt_trans (Nat.lt_of_le_of_lt
    (reps w (by omega : scale (d+1) y ≤ scale d (tier f (y/8) y)))
    (a _ (by omega))) (Desk.over e (by omega) (by omega : 6*(y/8)+2 ≤ y))

theorem climbing {U} (h : Lift U) {n} (w : 256 ≤ n) (f) {i j} (l : i ≤ j) :
    repeatOp U i f n ≤ repeatOp U j f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt
      (h _ w (p:=.ask) (by change 1 ≤ n;omega) (.ask : Run _ _ [n] [_])))

theorem strides {U} (e : Lift U) {x d f} (h : 256 ≤ x) (a : At x d f) (k) :
    At x (d+k) (repeatOp U k f) := by
  induction k with
  | zero => exact a
  | succ k ih => exact next h ih (e _)

theorem many {U} (e : Lift U) {f : Rate} {b : Rate}
    (p : ∀ n, 256 ≤ n → 1 ≤ b n) :
    Escapes (fun n => repeatOp U (b n) f n) f := by
  intro n h t v l a
  exact Nat.lt_of_lt_of_le (e f h l a) (climbing e h f (p n h))

theorem stage {U} (e : Lift U) {a f} (h : Track a f) :
    Track (fun x => a x+x) (fun n => repeatOp U n f n) := by
  intro x l y t
  exact Nat.lt_of_lt_of_le (strides e l (h x l) x y t)
    (climbing e (Nat.le_trans l t) f t)

def rank79 : Rate := fun _ => 2

def rank80 : Rate := fun x => rank79 x + x

theorem floor79 : Track rank79 Clocks.run :=
  fun _ h _ t => Altitude.stage79 (Nat.le_trans h t)

theorem floor80 : Track rank80 Breakup.run := stage Breakup.strict floor79
end Summit
namespace Summit
open ArrowRows Altitude

def count (a : Rate) (x : Nat) := scale (a x) x

theorem transfer {f a} (p : Track a f) {x y} (w : fits x y) :
    fits (step (count a) x) (f y) ∧ step (count a) x < f y := by
  have h := limitVal w.1 (p x w.1) w.2
  have t := Stair.iterUp (Stair.grows 0) (Nat.le_trans (by decide) w.1 : 4 ≤ x)
    (count a x)
  exact ⟨⟨Nat.le_trans w.1 (Nat.le_trans (Nat.le_add_right _ _) t),Nat.le_of_lt h⟩,h⟩
end Summit
end
end TreeColors

/- ColorPorts -/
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

/- ColorTraffic -/
namespace TreeColors
open Classical
noncomputable section
namespace Ports
open Desk

def once {A : Type} : List A → List A
  | [] => []
  | x::xs => if x ∈ xs then once xs else x::once xs

theorem onceSpec {A : Type} (l : List A) :
    (once l).Nodup ∧ ∀ x, x ∈ once l ↔ x ∈ l := by
  induction l with
  | nil => simp [once]
  | cons a l ih =>
    rw [once]
    split
    · rename_i e
      refine ⟨ih.1,?_⟩
      intro x
      rw [ih.2,List.mem_cons]
      exact ⟨fun t => .inr t,fun t => t.elim (fun eq => eq.symm ▸ e) id⟩
    rename_i e
    refine ⟨List.nodup_cons.mpr ⟨fun t => e ((ih.2 _).mp t),ih.1⟩,?_⟩
    intro x
    rw [List.mem_cons,List.mem_cons,ih.2]

abbrev Packet := Cmd × Cmd × Nat

def leftPort (e : Packet) := e.1

def rightPort (e : Packet) := e.2.1

def load (f n p q) := minimum (Solves f (Cmd.seq p q) n)

def traffic (f : Rate) (n : Nat) : List Packet :=
  once ((pool n).flatMap fun p =>
    (pool n).flatMap fun q =>
      (List.range (load f n p q)).map (fun j => (p,q,j)))

def cost (s : List Packet) :=
  minimum (fun k => ∃ c, valid leftPort rightPort s k c)

def switchTime (f n) := cost (traffic f n)

theorem legal {f n p q i} (u : depth p ≤ n) (v : depth q ≤ n) (l : i < load f n p q) :
    (p,q,i) ∈ traffic f n := by
  apply ((onceSpec _).2 _).mpr
  exact List.mem_flatMap.mpr ⟨_,covers u,List.mem_flatMap.mpr
    ⟨_,covers v,List.mem_map.mpr ⟨i,List.mem_range.mpr l,rfl⟩⟩⟩

theorem exactCost {s : List Packet} (h : s.Nodup) :
    (∃ c, valid leftPort rightPort s (cost s) c) ∧
      ∀ k, cost s ≤ k ↔ bound leftPort s k ∧ bound rightPort s k := by
  have b (L : Packet → Cmd) : bound L s s.length := fun _ => List.length_filter_le _ _
  obtain ⟨⟨c,w⟩,l⟩ := minimumSpec (P:=fun k => ∃ c, valid leftPort rightPort s k c)
    ⟨_,konig h (b _) (b _)⟩
  have u : valid rightPort leftPort s (cost s) c :=
    ⟨w.1,fun e i d j v t => w.2 e i d j v t.symm⟩
  refine ⟨⟨_,w⟩,fun k => ⟨fun q => ⟨fun x => Nat.le_trans (necessary h w x) q,
    fun x => Nat.le_trans (necessary h u x) q⟩,fun t => l _ (konig h t.1 t.2)⟩⟩

theorem block {p q f n} (u : depth p ≤ n) (v : depth q ≤ n) :
    load f n p q ≤ switchTime f n := by
  let s := traffic f n
  have b : s.Nodup := (onceSpec _).1
  have l := ((exactCost b).2 (cost s)).mp (Nat.le_refl _)
  let tag := fun i : Nat => (p,q,i)
  have a : ((List.range (load f n p q)).map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro i j h e
    exact (Nat.ne_of_lt h) (Prod.mk.inj (Prod.mk.inj e).2).2
  have sub : (List.range (load f n p q)).map tag ⊆ atPort leftPort s p := by
    intro e t
    obtain ⟨i,w,rfl⟩ := List.mem_map.mp t
    exact inside.mpr ⟨legal u v (List.mem_range.mp w),rfl⟩
  have t := Nat.le_trans (a.length_le_of_subset sub) (l.1 p)
  rw [List.length_map,List.length_range] at t
  exact t

theorem strict : Summit.Lift switchTime := by
  intro f n h p v a w
  have s : Solves f (.seq p .inc) n (v+1) := .seq w .inc
  have l : load f n p .inc = v+1 :=
    (List.cons.inj (unique (minimumSpec (P:=Solves f (.seq p .inc) n) ⟨_,s⟩).1 s)).1
  exact Nat.le_trans (Nat.le_of_eq l.symm) (block a (by change 1 ≤ n;omega))
end Ports
end
end TreeColors

/- ColorCorridor -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit ArrowRows Altitude

/-- Room zero and all further rooms through the incoming answer are used. -/
def corridor (U : Operator) (f : Rate) (n : Nat) :=
  repeatOp U (f n+1) f n
end Levels
namespace Ports

def run := Levels.corridor switchTime Breakup.run
end Ports
namespace Levels
open Summit ArrowRows Altitude

abbrev Index := Nat → Rate

def span (x d) := step (scale d) x + 1

def one : Index := fun _ d => d+1

def sweep (B : Index) : Index := fun x d => repeatOp (B x) (span x d) d

def Gaining (B : Index) := ∀ x, 256 ≤ x → ∀ d, d < B x d

structure Measures (U : Operator) (B : Index) : Prop where
  lifts : Lift U
  grows : Gaining B
  tracks : ∀ {x d f}, 256 ≤ x → At x d f → At x (B x d) (U f)

theorem basic {U} (e : Lift U) : Measures U one :=
  ⟨e,fun _ _ d => Nat.lt_succ_self d,fun h a => Summit.next h a (e _)⟩

theorem height {x} (h : 256 ≤ x) (d) : x+d ≤ scale d x := by
  induction d with
  | zero => exact Nat.le_of_lt ((regular 0).1 x (by omega))
  | succ d ih => exact Nat.lt_of_le_of_lt ih (scaleRises d h)

theorem spanBound {x} (h : 256 ≤ x) (d) : x+(x+d) < span x d := by
  have v := Stair.iterUp (Stair.grows 0) (by omega : 4 ≤ x) (scale d x)
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left (height h d) x) v)

theorem growsBy {P : Rate} (h : ∀ i, i < P i) (i j) :
    i + j ≤ repeatOp P j i := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.lt_of_le_of_lt ih (h _)

theorem sweepGain {B} (u : Gaining B) {x} (h : 256 ≤ x) (d) :
    2*d < sweep B x d := by
  have v := spanBound h d
  exact Nat.lt_of_lt_of_le (by omega : 2*d < d + span x d) (growsBy (u x h) d (span x d))

theorem block {U B} (e : Measures U B) {x d f} (h : 256 ≤ x)
    (a : At x d f) (k : Nat) :
    At x (repeatOp (B x) k d) (repeatOp U k f) := by
  induction k with
  | zero => exact a
  | succ k ih => exact e.tracks h ih

theorem unfoldRoom {U B} (e : Measures U B) :
    Measures (corridor U) (sweep B) := by
  refine ⟨fun f => many (b:=fun i => f i+1) e.lifts (fun _ _ => Nat.succ_le_succ (Nat.zero_le _)),
    fun _ h d => Nat.lt_of_le_of_lt (by omega : d ≤ 2*d) (sweepGain e.grows h d),?_⟩
  intro x d f h a y l
  have z : span x d ≤ f y+1 := Nat.le_trans (limitVal h a l) (Nat.le_succ _)
  exact Nat.lt_of_lt_of_le (block e h a (span x d) y l) (climbing e.lifts (by omega) f z)

theorem track {U B} (e : Measures U B) {a f} (h : Track a f) :
    Track (fun x => B x (a x)) (U f) := fun _ s => e.tracks s (h _ s)

theorem first : Measures (corridor Ports.switchTime) (sweep one) :=
  unfoldRoom (basic Ports.strict)
end Levels
namespace Summit
open Levels

def rank81 : Rate := fun x => sweep one x (rank80 x)

theorem floor81 : Track rank81 Ports.run := track first floor80
end Summit
end
end TreeColors

/- ColorCoins -/
namespace TreeColors
noncomputable section
namespace Coins
open Desk

def ways (a b r t : Nat) :=
  ∃ X : Rate, (∀ i, i ≤ r → ∃ y, a*X i + b*y = t) ∧
    ∀ i j, i ≤ r → j ≤ r → X i = X j → i=j

def request (f n a b r) :=
  2 ≤ a ∧ 2 ≤ b ∧ Nat.Coprime a b ∧
  Spectrum f n a ∧ Spectrum f n b ∧ Spectrum f n r

def complete (f n k) := ∀ a b r, request f n a b r → ∀ t, k ≤ t → ways a b r t

def threshold (f n) := minimum (complete f n)

def cutoff (a b r : Nat) := (a-1)*(b-1) + (a*b)*r
variable {a b r t : Nat}

theorem product (p : 2 ≤ a) (q : 2 ≤ b) (r) :
    cutoff a b r + a + b = (a*b)*(r+1) + 1 := by
  unfold cutoff
  have h := Nat.mul_le_mul_left a (by omega : 1 ≤ b)
  have j := Nat.mul_le_mul_right (b-1) (by omega : 1 ≤ a)
  rw [Nat.mul_one] at h
  rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at j
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_succ]
  omega

theorem simple (p : 2 ≤ a) (q : 2 ≤ b) (h : Nat.Coprime a b)
    (m : (a-1)*(b-1) ≤ t) : ∃ x y, a*x+b*y=t := by
  obtain ⟨j,e⟩ := Register.translate h (by omega) 0 t
  rw [Nat.zero_add] at e
  let x := j%b
  have l : x < b := Nat.mod_lt _ (by omega)
  have u : (a*x)%b=t%b := (Nat.mul_mod_mod ..).trans e
  have w : a*x ≤ t := by
    apply Nat.le_of_not_gt
    intro g
    have d := Nat.le_of_dvd (by omega : 0 < a*x-t) (Clocks.cancel u.symm)
    have k := Nat.mul_le_mul_left a (by omega : x ≤ b-1)
    have j' := product p q 0
    rw [Nat.mul_sub,Nat.mul_one] at k
    simp only [cutoff,Nat.mul_zero,Nat.add_zero] at j'
    omega
  obtain ⟨y,j'⟩ := Clocks.cancel u
  exact ⟨x,y,by omega⟩

theorem enough (p : 2 ≤ a) (q : 2 ≤ b) (h : Nat.Coprime a b)
    (m : cutoff a b r ≤ t) : ways a b r t := by
  unfold cutoff at m
  obtain ⟨x,y,w⟩ := simple p q h (by omega : (a-1)*(b-1) ≤ t-a*b*r)
  refine ⟨fun i => x+b*i,?_,?_⟩
  · intro i l
    refine ⟨y+a*(r-i),?_⟩
    simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm b a]
    have z : a*b*i+a*b*(r-i)=a*b*r := by rw [← Nat.mul_add,Nat.add_sub_of_le l]
    omega
  intro i j _ _ e
  exact Nat.mul_left_cancel (by omega : 0 < b) (Nat.add_left_cancel e)

theorem short (p : 2 ≤ a) (q : 2 ≤ b) (h : Nat.Coprime a b) (r) :
    ¬ways a b r (cutoff a b r - 1) := by
  rintro ⟨X,z,w⟩
  have pp := Nat.mul_pos (by omega : 0 < a-1) (by omega : 0 < b-1)
  have v : 0 < cutoff a b r := by unfold cutoff;omega
  have sol (i) (l : i < r+1) :
      ∃ j, j < r ∧ X i + 1 = b*(j+1) := by
    obtain ⟨y,eq⟩ := z i (by omega)
    have g := product p q r
    have e : a*(X i+1)+b*(y+1) = a*b*(r+1) := by
      rw [Nat.mul_succ,Nat.mul_succ];omega
    have d : b ∣ a*(X i+1) := by
      have c : b ∣ a*b*(r+1) := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left ..) _
      rw [← e] at c
      exact (Nat.dvd_add_left (Nat.dvd_mul_right b (y+1))).mp c
    obtain ⟨j,vj⟩ := h.symm.dvd_of_dvd_mul_left d
    have tj : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < b*j)
    have u : b*j < b*(r+1) := by
      have t : 0 < b*(y+1) := Nat.mul_pos (by omega) (Nat.succ_pos y)
      apply Nat.lt_of_mul_lt_mul_left (a:=a)
      rw [← vj,← Nat.mul_assoc a b,← e]
      exact Nat.lt_add_of_pos_right t
    have l := Nat.lt_of_mul_lt_mul_left u
    exact ⟨j-1,by omega,by rw [Nat.sub_add_cancel tj];exact vj⟩
  have cap : r+1 ≤ r := by
    refine Incidence.capacity (x:=fun i => X i + 1) (y:=fun j => b*(j+1)) sol ?_
    intro i j l u e
    exact w i j (by omega) (by omega) (Nat.succ.inj e)
  omega

theorem exactTest {f n k} :
    complete f n k ↔ ∀ a b r, request f n a b r → cutoff a b r ≤ k := by
  constructor
  · intro g a b r e
    exact Nat.le_of_not_gt (fun u => short e.1 e.2.1 e.2.2.1 r (g a b r e _ (by omega)))
  intro e a b r u t v
  exact enough u.1 u.2.1 u.2.2.1 (Nat.le_trans (e a b r u) v)

theorem optimal (f n) :
    complete f n (threshold f n) ∧ ∀ k, complete f n k → threshold f n ≤ k := by
  obtain ⟨m,h⟩ := Desk.bounded f n
  apply minimumSpec
  refine ⟨m*m+m*m*m,exactTest.mpr ?_⟩
  rintro a b r ⟨_,_,_,u,v,w⟩
  have l := h _ u
  have g := h _ v
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
    (Nat.mul_le_mul (Nat.mul_le_mul l g) (h _ w))

theorem strict : Summit.Lift threshold := by
  intro f n h p v e s
  have u : Spectrum f n 2 :=
    ⟨.seq (.seq .reset .inc) .inc,by simp [depth];omega,
      .seq (.seq .reset .inc) .inc⟩
  have b : Spectrum f n 3 :=
    ⟨.seq (.seq (.seq .reset .inc) .inc) .inc,
      by simp [depth];omega,.seq (.seq (.seq .reset .inc) .inc) .inc⟩
  have z := exactTest.mp (optimal f n).1 2 3 v
    ⟨by decide,by decide,by decide,u,b,⟨p,by omega,s⟩⟩
  change 2 + 6*v ≤ _ at z
  omega
end Coins
end
end TreeColors

/- ColorScaleUp -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk

abbrev Rule := Operator → Operator

abbrev Meter := Index → Index

def amplify (T : Rule) : Rule :=
  fun U f n => repeatOp T (f n+1) U f n

def reflect (P : Meter) : Meter :=
  fun B x d => repeatOp P (span x d) B x d

def Outruns (T S : Rule) :=
  ∀ {U}, Lift U → ∀ (f : Rate) {n}, 256 ≤ n → 0 < f n →
    ∀ {p v}, depth p ≤ n → Solves (S U f) p n v → v < T U f n

def Taller (P Q : Meter) :=
  ∀ {B}, Gaining B → ∀ {x}, 256 ≤ x → ∀ d, Q B x d < P B x d

structure Sound (T : Rule) (P : Meter) : Prop where
  valid : ∀ {U B}, Measures U B → Measures (T U) (P B)
  fast : Outruns T id
  cover : ∀ {B}, Gaining B → ∀ {x}, 256 ≤ x → ∀ d, sweep B x d ≤ P B x d

theorem passage : Sound corridor sweep := by
  refine ⟨fun e => unfoldRoom e,?_,by intros;exact Nat.le_refl _⟩
  intro U u f n h j p v t z
  exact Nat.lt_of_lt_of_le (u (U f) h t z)
    (climbing u h f (by omega : 2 ≤ f n+1))
variable {T S : Rule} {P Q : Meter}

theorem Outruns.more (e : Outruns T S) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (j : 0 < f n) : S U f n < T U f n :=
  e u f h j (p:=.ask) (by change 1 ≤ n;omega) .ask

theorem sweepHigher : Taller sweep id := by
  intro B b x h d
  have u := spanBound h d
  have r (k) (l : 2 ≤ k) : B x d < repeatOp (B x) k d := by
    induction l with
    | refl => exact b x h (B x d)
    | step _ ih => exact Nat.lt_trans ih (b x h _)
  exact r (span x d) (by omega)

theorem Sound.advances (t : Sound T P) : Taller P id :=
  by
  intro B b x h d
  exact Nat.lt_of_lt_of_le (sweepHigher b h d) (t.cover b h d)

theorem Taller.preserve (s : Taller P id) {B} (b : Gaining B) :
    Gaining (P B) :=
  fun x h d => Nat.lt_trans (b x h d) (s b h d)

theorem Sound.acts (t : Sound T P) {U} (u : Lift U) :
    Lift (T U) := (t.valid (basic u)).lifts

theorem manyMeasures (t : Sound T P) {U B} (e : Measures U B) (k) :
    Measures (repeatOp T k U) (repeatOp P k B) := by
  induction k with
  | zero => exact e
  | succ _ ih => exact t.valid ih

theorem manyGains (t : Taller P id) {B} (b : Gaining B) (k) :
    Gaining (repeatOp P k B) := by
  induction k with
  | zero => exact b
  | succ _ ih => exact t.preserve ih

theorem upMeters (t : Taller P id) {B} (b : Gaining B) {x}
    (h : 256 ≤ x) (d) {i j} (l : i ≤ j) :
    repeatOp P i B x d ≤ repeatOp P j B x d := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t (manyGains t b k) h d))

theorem upRules (t : Sound T P) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (z : 0 < f n) {i j} (l : i ≤ j) :
    repeatOp T i U f n ≤ repeatOp T j U f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt
      (Outruns.more t.fast (manyMeasures t (basic u) k).lifts f h z))

theorem leap (t : Sound T P) : Outruns (amplify T) T := by
  intro U u f n h z p v l a
  exact Nat.lt_of_lt_of_le (t.fast (t.acts u) f h z l a)
    (upRules t u f h z (by omega : 2 ≤ f n+1))

theorem leapMeter (t : Taller P id) : Taller (reflect P) P := by
  intro B b x h d
  have j := spanBound h d
  exact Nat.lt_of_lt_of_le (t (t.preserve b) h d)
    (upMeters t b h d (by omega : 2 ≤ span x d))

theorem faster (t : Sound T P) : Sound (amplify T) (reflect P) := by
  have k : Taller (reflect P) P := leapMeter t.advances
  constructor
  · intro U B e
    constructor
    · intro f n h p v l a
      exact (manyMeasures t e (f n+1)).lifts f h l a
    · intro x h d
      exact Nat.lt_trans ((t.valid e).grows x h d) (k e.grows h d)
    intro x d f h a y l
    have z : span x d ≤ f y+1 := Nat.le_trans (limitVal h a l) (Nat.le_succ _)
    exact weaken h (upMeters t.advances e.grows h d z)
      ((manyMeasures t e (f y+1)).tracks h a) y l
  · intro U u f n h z p v l a
    exact Nat.lt_trans (t.fast u f h z l a) (Outruns.more (leap t) u f h z)
  intro B b x h d
  exact Nat.le_trans (t.cover b h d) (Nat.le_of_lt (k b h d))

def control81 : Rule := corridor

def meter81 : Meter := sweep

def control82 : Rule := amplify control81

def meter82 : Meter := reflect meter81

theorem sound81 : Sound control81 meter81 := passage

theorem sound82 : Sound control82 meter82 := faster sound81
end Levels
end
end TreeColors

/- ColorPromotion -/
namespace TreeColors
noncomputable section
namespace Coins

def run := Levels.control82 threshold Ports.run
end Coins
namespace Summit
open Levels

def rank82 : Rate := fun x => meter82 one x (rank81 x)

theorem floor82 : Track rank82 Coins.run :=
  track (sound82.valid (basic Coins.strict)) floor81
end Summit
end
end TreeColors

/- ColorPasture -/
namespace TreeColors
noncomputable section
namespace Pasture

abbrev Cell := Nat × Nat

abbrev Grid := Nat → Nat → Prop

def room (S : Grid) (m : Nat) :=
  ∃ z : Nat → Cell, (∀ i, i < m → S (z i).1 (z i).2) ∧
    ∀ i j, i < m → j < m → z i = z j → i = j

def edges (S : Grid) (lo hi : List Cell) :=
  ∀ x y, S x y →
    ((y = 0 ∨ ¬S x (y-1)) → (x,y) ∈ lo) ∧
    ((¬S x (y+1)) → (x,y) ∈ hi)

def fenced (m k : Nat) :=
  ∃ (S : Grid) (b : Nat) (l r u v : List Cell),
    (∀ x y, S x y → x ≤ b ∧ y ≤ b) ∧ room S m ∧
    edges S l r ∧ edges (fun x y => S y x) u v ∧
    l.length + r.length + u.length + v.length ≤ k

def cap (k : Nat) := (k/4)*((k/2+1)/2)

theorem ends {S b l r} (bd : ∀ x y, S x y → y ≤ b)
    (e : edges S l r) {x y} (z : S x y) :
    x ∈ l.map Prod.fst ∧ x ∈ r.map Prod.fst := by
  have a := minimumSpec (P:=S x) ⟨y,z⟩
  have w := hasPeak (P:=S x) (bd x) ⟨y,z⟩
  refine ⟨List.mem_map.mpr ⟨(x,_),(e x _ a.1).1 ?_,rfl⟩,
    List.mem_map.mpr ⟨(x,_),(e x _ w.1).2 ?_,rfl⟩⟩
  · by_cases h : minimum (S x) = 0
    · exact .inl h
    right
    intro h'
    have := a.2 _ h'
    omega
  intro h
  have := w.2 _ h
  omega

theorem area {S m} (p : room S m) {a b : List Nat}
    (g : ∀ x y, S x y → x ∈ a ∧ y ∈ b) :
    m ≤ a.length * b.length := by
  obtain ⟨z,q,r⟩ := p
  have nd : ((List.range m).map z).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun u v l h => Nat.ne_of_lt l (r _ _ (List.mem_range.mp u) (List.mem_range.mp v) h)
  have count (t : List Nat) :
      (t.flatMap fun i => b.map (Prod.mk i)).length = t.length*b.length := by
    induction t with
    | nil => simp
    | cons x t ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  have sub : (List.range m).map z ⊆ a.flatMap (fun i => b.map (Prod.mk i)) := by
    intro c h
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp h
    have d := g _ _ (q i (List.mem_range.mp j))
    exact List.mem_flatMap.mpr ⟨_,d.1,List.mem_map.mpr ⟨_,d.2,rfl⟩⟩
  have n := nd.length_le_of_subset sub
  rwa [List.length_map,List.length_range,count] at n

theorem balance {a b p q : Nat} (l : a+b ≤ p+q) (h : a ≤ p) (s : p ≤ q) :
    a*b ≤ p*q := by
  have j := Nat.mul_le_mul_left a (by omega : b ≤ q+(p-a))
  rw [Nat.mul_add] at j
  have t := Nat.mul_le_mul_right (p-a) (Nat.le_trans h s)
  rw [Nat.mul_comm q,Nat.sub_mul] at t
  have g := Nat.mul_le_mul_right q h
  omega

theorem square {a b k : Nat} (l : 2*(a+b) ≤ k) : a*b ≤ cap k := by
  unfold cap
  by_cases s : a ≤ k/4
  · exact balance (by omega) s (by omega)
  rw [Nat.mul_comm a]
  exact balance (by omega) (by omega) (by omega)

theorem upper {m k} (p : fenced m k) : m ≤ cap k := by
  obtain ⟨S,b,l,r,u,v,h,a,e,f,j⟩ := p
  let A := if l.length ≤ r.length then l else r
  let B := if u.length ≤ v.length then u else v
  have c : m ≤ (A.map Prod.fst).length*(B.map Prod.fst).length := by
    apply area a
    intro x y w
    have i := ends (fun x y z => (h x y z).2) e w
    have k := ends (fun x y z => (h y x z).1) f (x:=y) (y:=x) w
    constructor
    · unfold A;split <;> simp_all only
    · unfold B;split <;> simp_all only
  rw [List.length_map,List.length_map] at c
  apply Nat.le_trans c (square _)
  unfold A B
  split <;> split <;> omega

def box (w h : Nat) : Grid := fun x y => x < w ∧ y < h

def rim (w y : Nat) := (List.range w).map (fun x => (x,y))

theorem walls (w h) : edges (box w h) (rim w 0) (rim w (h-1)) := by
  rintro x y ⟨a,b⟩
  constructor
  · intro d
    have u : y = 0 := d.elim id (fun z => False.elim (z ⟨a,by omega⟩))
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr a,by rw [u]⟩
  intro d
  have u : y = h-1 := by
    have z : ¬y+1 < h := fun p => d ⟨a,p⟩
    omega
  exact List.mem_map.mpr ⟨x,List.mem_range.mpr a,by rw [u]⟩

theorem rectangle {m w h} (a : m ≤ w*h) : room (box w h) m := by
  refine ⟨fun i => (i%w,i/w),?_,?_⟩
  · intro i x
    have q := Nat.lt_of_lt_of_le x a
    have p := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt q)
    exact ⟨Nat.mod_lt _ p,(Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm];exact q)⟩
  intro i j _ _ e
  have z := Prod.mk.inj e
  have g := Nat.div_add_mod i w
  rw [z.1,z.2,Nat.div_add_mod] at g
  exact g.symm

theorem build {m k} (t : m ≤ cap k) : fenced m k := by
  let w := k/4
  let h := (k/2+1)/2
  refine ⟨box w h,k,rim w 0,rim w (h-1),rim h 0,rim h (w-1),?_,
    rectangle t,walls _ _,?_,?_⟩
  · rintro x y ⟨l,r⟩
    unfold w at l
    unfold h at r
    omega
  · have e : (fun x y => box w h y x) = box h w := by
      funext x y
      exact propext And.comm
    rw [e]
    exact walls h w
  simp only [rim,List.length_map,List.length_range,w,h]
  omega
open Desk

def enough (f n k) := ∀ m, Spectrum f n m → fenced m k

def price (f n) := minimum (enough f n)

theorem possible (f n) : enough f n (price f n) ∧ ∀ j, enough f n j → price f n ≤ j := by
  obtain ⟨w,h⟩ := bounded f n
  apply minimumSpec
  refine ⟨4*(w+1),?_⟩
  intro m p
  apply build
  unfold cap
  apply Nat.le_trans (h m p)
  exact Nat.le_trans (by omega : w ≤ 4*(w+1)/4)
    (Nat.le_mul_of_pos_right _ (by omega))
end Pasture
namespace Desk
open Cmd

theorem plusK (k x) : repeatOp Nat.succ k x = x+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatOp,ih];rfl

theorem timesTwo (f x) : Solves f (raise inc) x (x*2) := by
  rw [show x*2 = x+x by omega,← plusK]
  exact .seq .dup (.seq (cycling (p:=inc) (g:=Nat.succ) (fun _ => .inc) x x) .del)

theorem largeArea {f n p v} (h : 256 ≤ n) (l : depth p ≤ n) (s : Solves f p n v) :
    ∃ m, Spectrum f n m ∧ v*v < m := by
  let q := raise (raise inc)
  let y := v+1
  let grow := fun a : Nat => a*2
  have z : depth q ≤ 256 := by decide
  have a : Solves f q y (repeatOp grow y y) :=
    .seq .dup (.seq (cycling (g:=grow) (timesTwo f) y y) .del)
  refine ⟨_,⟨.seq (.seq p inc) q,by simp only [depth];omega,.seq (.seq s .inc) a⟩,?_⟩
  have r (k) : repeatOp grow k y = y*2^k := by
    induction k with
    | zero => simp [repeatOp]
    | succ k ih => rw [repeatOp,ih,Nat.pow_succ,← Nat.mul_assoc]
  rw [r]
  have b := Nat.lt_two_pow_self (n:=y)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left v (by omega : v ≤ 2^y))
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
end Desk
namespace Pasture
open Desk

theorem strict : Summit.Lift price := by
  intro f n h p v l s
  obtain ⟨m,a,z⟩ := largeArea h l s
  have q := upper ((possible f n).1 m a)
  apply Nat.lt_of_not_ge
  intro u
  unfold cap at q
  exact Nat.not_le_of_gt z (Nat.le_trans q (Nat.mul_le_mul (by omega) (by omega)))
end Pasture
end
end TreeColors

/- ColorLadders -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk

def along (a : Nat → Rule) : Rule := fun U f n => a (f n+1) U f n

def traceAt (b : Nat → Meter) : Meter := fun B x d => b (span x d) B x d

structure Chain (a : Nat → Rule) (b : Nat → Meter) : Prop where
  works : ∀ i, Sound (a i) (b i)
  rises : ∀ i, Outruns (a (i+1)) (a i)
  raises : ∀ i, Taller (b (i+1)) (b i)
variable {a : Nat → Rule} {b : Nat → Meter}

theorem Chain.ascend (e : Chain a b) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (z : 0 < f n) {i j} (s : i ≤ j) :
    a i U f n ≤ a j U f n := by
  induction s with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (Outruns.more (e.rises k) u f h z))

theorem Chain.higher (e : Chain a b) {B} (u : Gaining B) {x}
    (h : 256 ≤ x) (d) {i j} (s : i ≤ j) :
    b i B x d ≤ b j B x d := by
  induction s with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (e.raises k u h d))

theorem Chain.atIndex (e : Chain a b) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (z : 0 < f n) {i} (s : i ≤ f n)
    {p v} (w : depth p ≤ n) (r : Solves (a i U f) p n v) :
    v < along a U f n :=
  Nat.lt_of_lt_of_le (e.rises i u f h z w r)
    (e.ascend u f h z (Nat.succ_le_succ s))

theorem Chain.past (e : Chain a b) : Outruns (along a) (a 0) := by
  intro U u f n h z p v w r
  exact e.atIndex u f h z (Nat.zero_le _) w r

theorem Chain.higherIndex (e : Chain a b) {B} (u : Gaining B) {x}
    (h : 256 ≤ x) (d) {i} (q : i < span x d) :
    b i B x d < traceAt b B x d :=
  Nat.lt_of_lt_of_le (e.raises i u h d) (e.higher u h d q)

theorem Chain.higherZero (e : Chain a b) : Taller (traceAt b) (b 0) := by
  intro B u x h d
  exact e.higherIndex u h d (Nat.succ_pos _)

theorem Chain.sound (e : Chain a b) : Sound (along a) (traceAt b) := by
  constructor
  · intro U B q
    constructor
    · intro f n h p v w s
      exact ((e.works (f n+1)).valid q).lifts f h w s
    · intro x h d
      exact ((e.works (span x d)).valid q).grows _ h _
    intro x d f h t y l
    have v : span x d ≤ f y+1 := Nat.le_trans (limitVal h t l) (Nat.le_succ _)
    exact weaken h (e.higher q.grows h d v)
      (((e.works (f y+1)).valid q).tracks h t) y l
  · intro U u f n h z p v w r
    exact (e.works (f n+1)).fast u f h z w r
  intro B u x h d
  exact (e.works (span x d)).cover u h d

abbrev Engine := Rule → Rule

abbrev Gauge := Meter → Meter

structure Improves (X : Engine) (Y : Gauge) : Prop where
  preserves : ∀ {T P}, Sound T P → Sound (X T) (Y P)
  outruns : ∀ {T P}, Sound T P → Outruns (X T) T
  taller : ∀ {T P}, Sound T P → Taller (Y P) P

theorem initial : Improves amplify reflect :=
  ⟨fun t => faster t,fun t => leap t,fun t => leapMeter t.advances⟩
variable {X : Engine} {Y : Gauge} {T : Rule} {P : Meter}

def climb (X : Engine) : Engine := fun T => along (fun k => repeatOp X k T)

def gauge (Y : Gauge) : Gauge := fun P => traceAt (fun k => repeatOp Y k P)

theorem Improves.series (e : Improves X Y) (t : Sound T P) :
    Chain (fun k => repeatOp X k T) (fun k => repeatOp Y k P) := by
  have l (k) : Sound (repeatOp X k T) (repeatOp Y k P) := by
    induction k with
    | zero => exact t
    | succ k ih => exact e.preserves ih
  exact ⟨l,fun k => e.outruns (l k),fun k => e.taller (l k)⟩

theorem Improves.climb (e : Improves X Y) : Improves (climb X) (gauge Y) :=
  ⟨fun t => (e.series t).sound,fun t => (e.series t).past,
    fun t => (e.series t).higherZero⟩

def engine83 := climb amplify

def gauge83 := gauge reflect

def control83 := engine83 control82

def meter83 := gauge83 meter82

theorem imp83 : Improves engine83 gauge83 := initial.climb

theorem sound83 : Sound control83 meter83 := imp83.preserves sound82
end Levels
end
end TreeColors

/- ColorEnclosure -/
namespace TreeColors
noncomputable section
namespace Pasture

def run := Levels.control83 price Coins.run
end Pasture
namespace Summit
open Levels

def rank83 : Rate := fun x => meter83 one x (rank82 x)

theorem floor83 : Track rank83 Pasture.run :=
  track (sound83.valid (basic Pasture.strict)) floor82
end Summit
end
end TreeColors

/- ColorEngines -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk

abbrev Maker := Engine → Engine

abbrev ScaleMaker := Gauge → Gauge

structure Builds (F : Maker) (G : ScaleMaker) : Prop where
  gives : ∀ {X Y}, Improves X Y → Improves (F X) (G Y)
  further : ∀ {X Y T P}, Improves X Y → Sound T P → Outruns (F X T) (X T)
  above : ∀ {X Y T P}, Improves X Y → Sound T P → Taller (G Y P) (Y P)

theorem baseMaker : Builds climb gauge := by
  refine ⟨fun e => e.climb,?_,?_⟩
  · intro X Y T P e t U u f n h j p v l a
    exact (e.series t).atIndex u f h j (i:=1) j l a
  intro X Y T P e t B b x h d
  have k := spanBound h d
  exact (e.series t).higherIndex b h d (i:=1) (by omega)

def traverse {A : Type} (c : Nat → A → A) : Nat → A → A
  | 0, X => X
  | k+1, X => c k (traverse c k X)

def combine (c : Nat → Maker) : Maker :=
  fun X T => along (fun i => traverse c i X T)

def combineGauge (b : Nat → ScaleMaker) : ScaleMaker :=
  fun Y P => traceAt (fun i => traverse b i Y P)
variable {c : Nat → Maker} {b : Nat → ScaleMaker}
variable {X : Engine} {Y : Gauge} {T : Rule} {P : Meter}

theorem pieces (w : ∀ i, Builds (c i) (b i)) (e : Improves X Y) (k) :
    Improves (traverse c k X) (traverse b k Y) := by
  induction k with
  | zero => exact e
  | succ k ih => exact (w k).gives ih

theorem partialChain (w : ∀ i, Builds (c i) (b i)) (e : Improves X Y)
    (t : Sound T P) :
    Chain (fun i => traverse c i X T) (fun i => traverse b i Y P) :=
  ⟨fun i => (pieces w e i).preserves t,
   fun i => (w i).further (pieces w e i) t,
   fun i => (w i).above (pieces w e i) t⟩

theorem combineOK (w : ∀ i, Builds (c i) (b i)) :
    Builds (combine c) (combineGauge b) := by
  constructor
  · intro X Y e
    constructor
    · intro T P t
      exact (partialChain w e t).sound
    · intro T P t U u f n h j p v l a
      exact (pieces w e (f n+1)).outruns t u f h j l a
    intro T P t B u x h d
    exact (pieces w e (span x d)).taller t u h d
  · intro X Y T P e t
    exact (partialChain w e t).past
  intro X Y T P e t
  exact (partialChain w e t).higherZero

inductive Plan where
  | bud
  | fan (child : Nat → Plan)

def Plan.act : Plan → Maker
  | .bud => climb
  | .fan a => combine (fun i => (a i).act)

def Plan.read : Plan → ScaleMaker
  | .bud => gauge
  | .fan a => combineGauge (fun i => (a i).read)

theorem Plan.builds (p : Plan) : Builds p.act p.read := by
  induction p with
  | bud => exact baseMaker
  | fan a ih => exact combineOK ih

def uniform : Nat → Plan
  | 0 => .bud
  | k+1 => .fan (fun _ => uniform k)

def canopy : Plan := .fan uniform

def engine84 := canopy.act engine83

def gauge84 := canopy.read gauge83

def control84 := engine84 control83

def meter84 := gauge84 meter83

theorem imp84 : Improves engine84 gauge84 := canopy.builds.gives imp83

theorem sound84 : Sound control84 meter84 := imp84.preserves sound83
end Levels
end
end TreeColors

/- ColorFreight -/
namespace TreeColors
noncomputable section
namespace Freight

def demands : List Int → List Int
  | [] => []
  | [_] => [0]
  | x::y::l => (x-y) :: demands (y::l)

def cost : List Int → Nat
  | [] => 0
  | x::l => x.natAbs + cost l

def center (t : Int) (l : List Int) := l.map (fun x => x-t)

def work (l : List Int) (t : Int) := cost (center t l)

def saved (l : List Int) (k) :=
  ∃ v, demands v = demands l ∧ cost v ≤ k

def budget (l : List Int) := minimum (saved l)

def left (l : List Int) (t : Int) := l.countP (fun x => decide (x ≤ t))

def right (l : List Int) (t : Int) := l.countP (fun x => decide (t ≤ x))

def median (l : List Int) (t : Int) :=
  l.length ≤ 2*left l t ∧ l.length ≤ 2*right l t

theorem valid (l t) : demands (center t l) = demands l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change (a-t-(b-t)) :: demands (center t (b::l)) = (a-b) :: demands (b::l)
      rw [ih,show a-t-(b-t)=a-b by omega]

theorem sameSize (l) : (demands l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => rw [demands,List.length_cons,ih,List.length_cons];rfl

theorem circulate {l v : List Int} (a : demands v = demands l) :
    ∃ t, v = center t l := by
  have e : v.length = l.length := by rw [← sameSize v,a,sameSize]
  induction l generalizing v with
  | nil => exact ⟨0,List.eq_nil_of_length_eq_zero e⟩
  | cons x l ih =>
    cases v with
    | nil => simp at e
    | cons u v =>
      cases l with
      | nil =>
        have r : v = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj e)
        exact ⟨x-u,by simp [center,r];omega⟩
      | cons y l =>
        cases v with
        | nil => simp at e
        | cons z v =>
          rw [demands,demands] at a
          obtain ⟨s,d⟩ := List.cons.inj a
          obtain ⟨t,q⟩ := ih d (Nat.succ.inj e)
          have k := (List.cons.inj q).1
          refine ⟨t,?_⟩
          change u::z::v = (x-t)::center t (y::l)
          have eq : z=y-t := k
          rw [show u=x-t by omega,q]

theorem costUp (l t) : work l (t+1)+l.length = work l t+2*left l t := by
  induction l with
  | nil => simp [work,center,cost,left]
  | cons x l ih =>
    change (x-(t+1)).natAbs + work l (t+1) + (l.length+1) =
      (x-t).natAbs + work l t + 2*left (x::l) t
    unfold left at *
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> omega

theorem costDown (l t) : work l (t-1)+l.length = work l t+2*right l t := by
  induction l with
  | nil => simp [work,center,cost,right]
  | cons x l ih =>
    change (x-(t-1)).natAbs + work l (t-1) + (l.length+1) =
      (x-t).natAbs + work l t + 2*right (x::l) t
    unfold right at *
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> omega

theorem move (l) {t s : Int} (q : t ≤ s) :
    left l t ≤ left l s ∧ right l s ≤ right l t := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x l ih =>
    unfold left right at *
    simp only [List.countP_cons,decide_eq_true_eq]
    constructor <;> split <;> split <;> omega

theorem centerMin {l t} : median l t ↔ ∀ s, work l t ≤ work l s := by
  constructor
  · intro u s
    have p (k : Nat) : work l t ≤ work l (t+k) ∧ work l t ≤ work l (t-k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have a := (move l (show t ≤ t+k by omega)).1
        have b := (move l (show t-k ≤ t by omega)).2
        have j := costUp l (t+k)
        have i := costDown l (t-k)
        rw [show t+↑(k+1:Nat) = t+k+1 by omega,show t-↑(k+1:Nat) = t-k-1 by omega]
        unfold median at u
        omega
    rcases Int.le_total t s with h|h
    · have a := (p (s-t).toNat).1
      rwa [show t+↑(s-t).toNat=s by omega] at a
    have a := (p (t-s).toNat).2
    rwa [show t-↑(t-s).toNat=s by omega] at a
  intro u
  have j := costUp l t
  have i := costDown l t
  have p := u (t+1)
  have q := u (t-1)
  unfold median
  omega

theorem optimum (l) : saved l (budget l) ∧ ∀ k, saved l k → budget l ≤ k :=
  minimumSpec ⟨cost l,l,rfl,Nat.le_refl _⟩

theorem exactCost (l t) : budget l = work l t ↔ median l t := by
  have g := optimum l
  have a (s) : budget l ≤ work l s := g.2 _ ⟨center s l,valid l s,Nat.le_refl _⟩
  rw [centerMin]
  constructor
  · intro h s
    rw [← h]
    exact a s
  intro m
  obtain ⟨v,p,q⟩ := g.1
  obtain ⟨s,rfl⟩ := circulate p
  exact Nat.le_antisymm (a t) (Nat.le_trans (m s) q)
open Desk

def manifest (f n) (l : List Int) :=
  l.length ≤ n ∧ ∀ x, x ∈ l → Spectrum f n x.natAbs

def service (f n k) := ∀ l, manifest f n l → saved l k

def price (f n) := minimum (service f n)

theorem cap {f n b} (g : ∀ m, Spectrum f n m → m ≤ b)
    (l : List Int) (p : ∀ x, x ∈ l → Spectrum f n x.natAbs) :
    cost l ≤ l.length*b := by
  induction l with
  | nil => simp [cost]
  | cons x l ih =>
    rw [cost,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*b)]
    exact Nat.add_le_add (g _ (p _ List.mem_cons_self)) (ih (fun a h => p a (List.mem_cons_of_mem _ h)))

theorem ready (f n) : service f n (price f n) ∧ ∀ k, service f n k → price f n ≤ k := by
  obtain ⟨b,q⟩ := bounded f n
  apply minimumSpec
  refine ⟨n*b,?_⟩
  intro l h
  exact ⟨l,rfl,Nat.le_trans (cap q l h.2) (Nat.mul_le_mul_right _ h.1)⟩

theorem two (v : Nat) : budget [0,↑v] = v := by
  have m : median [0,↑v] 0 := by
    simp only [median,left,right,List.length_cons,List.length_nil,List.countP_cons,
      List.countP_nil,decide_eq_true_eq]
    split <;> simp <;> omega
  rw [(exactCost _ _).mpr m]
  simp [work,cost,center]

theorem strict : Summit.Lift price := by
  intro f n h p v w a
  have s : manifest f n [0,↑(v+1:Nat)] := by
    refine ⟨by simp;omega,?_⟩
    intro x r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl
    · exact ⟨.reset,by change 1 ≤ 2*n;omega,.reset⟩
    rw [Int.natAbs_natCast]
    exact Desk.next h w a
  have u := (optimum _).2 _ ((ready f n).1 _ s)
  rwa [two] at u
end Freight
end
end TreeColors

/- ColorRingFlow -/
namespace TreeColors
noncomputable section
namespace Freight

def run := Levels.control84 price Pasture.run
end Freight
namespace Summit
open Levels

def rank84 : Rate := fun x => meter84 one x (rank83 x)

theorem floor84 : Track rank84 Freight.run :=
  track (sound84.valid (basic Freight.strict)) floor83
end Summit
end
end TreeColors
