import ColorParty

/-! The largest output of a halting program. A program consists of a
recursive procedure and a main expression. Its cost is the total number of
syntax nodes in both. There are no large literals or comparison primitives. -/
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

def eighthEntry := Machine.best seventhEntry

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

theorem escapes (p e : Expr) {n} (h : cost p + cost e < n) :
    ¬Eval p e n 0 0 (best n) := fun r => Nat.lt_irrefl _ (exceed h r)

end Machine

end
end TreeColors
