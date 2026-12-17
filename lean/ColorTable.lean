import ColorRewriteScale

/-! A finite-model problem for relational arithmetic and recursive clauses.
A table may be partial or have many outputs for a query. In particular
we impose neither termination nor computability of the recursion. -/
namespace TreeColors
open Classical
noncomputable section
namespace Table
open Machine

structure Base (D : Type) where
  z : D
  S : D → D → Prop
  add : D → D → D → Prop
  mul : D → D → D → Prop

structure Laws {D : Type} (b : Base D) : Prop where
  nonzero : ∀ {a}, ¬b.S a b.z
  inj : ∀ {a c d}, b.S a d → b.S c d → a = c
  a0 : ∀ {a d}, b.add a b.z d → d = a
  aS : ∀ {a c e d}, b.S c e → b.add a e d → ∃ w, b.add a c w ∧ b.S w d
  m0 : ∀ {a d}, b.mul a b.z d → d = b.z
  mS : ∀ {a c e d}, b.S c e → b.mul a e d → ∃ w, b.mul a c w ∧ b.add w a d

def Num {D : Type} (b : Base D) : Nat → D → Prop
  | 0,x => x = b.z
  | i+1,x => ∃ y, Num b i y ∧ b.S y x

abbrev Facts (D : Type) := D → D → D → D → Prop

inductive Holds {D : Type} (b : Base D) (R : Facts D) : Expr → Facts D
  | lit {x y z} : Holds b R .zero x y z b.z
  | vx {x y z} : Holds b R .x x y z x
  | vy {x y z} : Holds b R .y x y z y
  | vz {x y z} : Holds b R .z x y z z
  | up {e x y z u v} : Holds b R e x y z u → b.S u v → Holds b R (.inc e) x y z v
  | down {e x y z u v} : Holds b R e x y z u →
      ((u = b.z ∧ v = b.z) ∨ b.S v u) → Holds b R (.dec e) x y z v
  | times {e f x y z u v w} : Holds b R e x y z u → Holds b R f x y z v →
      b.mul u v w → Holds b R (.mul e f) x y z w
  | yes {e f g x y z v} : Holds b R e x y z b.z → Holds b R f x y z v →
      Holds b R (.test e f g) x y z v
  | no {e f g x y z u v} : Holds b R e x y z u → u ≠ b.z → Holds b R g x y z v →
      Holds b R (.test e f g) x y z v
  | call {e f g x y z u v w s} : Holds b R e x y z u → Holds b R f x y z v →
      Holds b R g x y z w → R u v w s → Holds b R (.call e f g) x y z s

def Fixed {D : Type} (b : Base D) (p : Expr) (R : Facts D) :=
  ∀ x y z v, R x y z v ↔ Holds b R p x y z v

/-- Size m is admissible if the recursion equation and a distinguished
output fact can both hold on m points. -/
def Model (n : Nat) (p e : Expr) (m : Nat) :=
  ∃ (b : Base (Fin m)) (R : Facts (Fin m)), Laws b ∧ Fixed b p R ∧
    ∃ x y, Num b n x ∧ Holds b R e x b.z b.z y

def Score (n : Nat) (p e : Expr) (m : Nat) :=
  cost p + cost e ≤ n ∧ Model n p e m ∧ ∀ k, Model n p e k → m ≤ k

def best (n : Nat) := peak (fun m => ∃ p e, Score n p e m)

end Table

def twelfthEntry := Table.best eleventhEntry

namespace Table
open Machine
variable {D : Type} {b : Base D} {R : Facts D}

theorem nonzero (l : Laws b) {n x} (a : Num b (n+1) x) : x ≠ b.z := by
  obtain ⟨u,_,e⟩ := a
  exact fun w => l.nonzero (w ▸ e)

theorem rigid (l : Laws b) {i j : Nat} {x} (a : Num b i x) (c : Num b j x) :
    i = j := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (nonzero l c a)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (nonzero l a c)
    | succ j =>
      obtain ⟨u,h,s⟩ := a
      obtain ⟨v,g,t⟩ := c
      obtain rfl := l.inj s t
      exact congrArg Nat.succ (ih h g)

theorem addSound (l : Laws b) {i j : Nat} {x y z} (a : Num b i x) (c : Num b j y)
    (p : b.add x y z) : Num b (i+j) z := by
  induction j generalizing y z with
  | zero =>
    change y = b.z at c
    subst y
    rw [l.a0 p];exact a
  | succ j ih =>
    obtain ⟨v,h,s⟩ := c
    obtain ⟨w,e,t⟩ := l.aS s p
    exact ⟨w,ih h e,t⟩

theorem mulSound (l : Laws b) {i j : Nat} {x y z} (a : Num b i x) (c : Num b j y)
    (p : b.mul x y z) : Num b (i*j) z := by
  induction j generalizing y z with
  | zero =>
    change y = b.z at c
    subst y
    rw [Nat.mul_zero]
    exact l.m0 p
  | succ j ih =>
    obtain ⟨v,h,s⟩ := c
    obtain ⟨w,e,t⟩ := l.mS s p
    rw [Nat.mul_succ]
    exact addSound l (ih h e) a t

theorem decrement (l : Laws b) {n : Nat} {x y} (h : Num b n x)
    (p : (x = b.z ∧ y = b.z) ∨ b.S y x) : Num b (n-1) y := by
  cases n with
  | zero =>
    change x = b.z at h
    subst x
    exact (p.resolve_right l.nonzero).2
  | succ n =>
    have u := p.resolve_left (fun e => nonzero l h e.1)
    obtain ⟨v,w,t⟩ := h
    rw [l.inj u t]
    exact w

/-- Induction on the concrete halting derivation works even when
the table has cyclic or ambiguous entries at other arguments. -/
theorem sound {p e a c d v} (l : Laws b) (eq : Fixed b p R)
    (h : Eval p e a c d v) : ∀ {x y z w}, Num b a x → Num b c y → Num b d z →
    Holds b R e x y z w → Num b v w := by
  induction h with
  | lit => intro _ _ _ _ _ _ _ r; cases r; exact rfl
  | vx => intro _ _ _ _ u _ _ r; cases r; exact u
  | vy => intro _ _ _ _ _ u _ r; cases r; exact u
  | vz => intro _ _ _ _ _ _ u r; cases r; exact u
  | up _ ih =>
    intro _ _ _ _ a c d r
    cases r with
    | up t u => exact ⟨_,ih a c d t,u⟩
  | down _ ih =>
    intro _ _ _ _ a c d r
    cases r with
    | down t u => exact decrement l (ih a c d t) u
  | product _ _ i j =>
    intro _ _ _ _ a c d r
    cases r with
    | times q t u => exact mulSound l (i a c d q) (j a c d t) u
  | yes _ _ i j =>
    intro _ _ _ _ a c d r
    cases r with
    | yes _ u => exact j a c d u
    | no t w _ => exact False.elim (w (i a c d t))
  | no _ _ i j =>
    intro _ _ _ _ a c d r
    cases r with
    | no _ _ u => exact j a c d u
    | yes t _ => exact False.elim (nonzero l (i a c d t) rfl)
  | run _ _ _ _ i j k t =>
    intro _ _ _ _ a c d r
    cases r with
    | call u v w s =>
      exact t (i a c d u) (j a c d v) (k a c d w) ((eq ..).mp s)

theorem chainPoints {n x} (h : Num b n x) : ∀ i ≤ n, ∃ w, Num b i w := by
  induction n generalizing x with
  | zero =>
    intro i p
    have e : i = 0 := by omega
    exact ⟨x,e.symm ▸ h⟩
  | succ n ih =>
    intro i p
    rcases Nat.eq_or_lt_of_le p with u|u
    · exact ⟨x,u.symm ▸ h⟩
    obtain ⟨y,r,_⟩ := h
    exact ih r i (by omega)

theorem cardinal {m : Nat} {b : Base (Fin m)} (l : Laws b) {n x} (h : Num b n x) :
    n < m := by
  let value := fun u => if t : ∃ i, Num b i u then choose t else 0
  have sub : List.range (n+1) ⊆ List.ofFn value := by
    intro i hi
    obtain ⟨w,u⟩ := chainPoints h i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    have e : ∃ i, Num b i w := ⟨i,u⟩
    apply List.mem_ofFn.mpr
    refine ⟨w,?_⟩
    unfold value
    rw [dite_eq_left e]
    exact rigid l (choose_spec e) u
  have v := List.nodup_range.length_le_of_subset sub
  rwa [List.length_range,List.length_ofFn] at v

theorem forcedSize {p e n v m} (h : Eval p e n 0 0 v) (u : Model n p e m) :
    v < m := by
  obtain ⟨b,R,l,eq,x,y,a,g⟩ := u
  exact cardinal l (sound l eq h a rfl rfl g)

end Table

end
end TreeColors
