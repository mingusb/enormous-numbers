import TreeBegin
import TreeMaximum
namespace TreeTape.Equivalence
open TreeExistence TreeTape.Ops Classical
open SetCoding (N)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

theorem nInj : Function.Injective N := by
  intro a b e
  rcases lt_trichotomy a b with h|h|h
  · have s := (SetCoding.num_mem a b).mpr h
    rw [e] at s
    exact (ZFSet.mem_irrefl _ s).elim
  · exact h
  · have s := (SetCoding.num_mem b a).mpr h
    rw [e] at s
    exact (ZFSet.mem_irrefl _ s).elim

def value (x : Z) := Function.invFun N x
@[simp] theorem valueN (k : ℕ) : value (N k) = k := Function.leftInverse_invFun nInj k

def tint (n : ℕ) : Color := (decide (n=1),decide (n=2))
def shade (c : Color) : ℕ := if c.1 then 1 else if c.2 then 2 else 0
theorem tint_inj {x y : ℕ} (a : x ≤ 2) (b : y ≤ 2) (h : tint x = tint y) : x=y := by
  simp only [tint,Prod.mk.injEq,decide_eq_decide] at h;omega
theorem shade_ok (c : Color) : shade c ≤ 2 := by rcases c with ⟨x,y⟩; cases x <;> cases y <;> decide
theorem tint_shade (c : Color) (a : ¬(c.1=true ∧ c.2=true)) : tint (shade c) = c := by
  rcases c with ⟨x,y⟩
  cases x <;> cases y <;> simp_all [tint,shade]

structure Indexing (t : T) (m : ℕ) (node : ℕ → Z) : Prop where
  ent : ∀ i, i<m → node i ∈ t.v
  all : ∀ w ∈ t.v, ∃ i, i<m ∧ node i = w
  ord : ∀ i, i<m → ∀ j, j<m → t.rel (node i) (node j) → i≤j

variable {m x y z : ℕ} {t : T} {node : ℕ → Z} {p : Mem}

theorem Indexing.inj (e : Indexing t m node) (a : x<m) (b : y<m) (h : node x=node y) : x=y :=
  Nat.le_antisymm (e.ord x a y b (by rw [h];exact t.refl _ (e.ent _ b)))
    (e.ord y b x a (by rw [h];exact t.refl _ (e.ent _ b)))

structure Parent (t : T) (m : ℕ) (node : ℕ → Z) (p : Mem) : Prop extends Indexing t m node where
  lower : parentOK p m
  below : ∀ i, 0<i → i<m → t.rel (node (p i)) (node i)
  highest : ∀ i, i<m → ∀ k, k<i → t.rel (node k) (node i) → t.rel (node k) (node (p i))

theorem flipMeet {x y z : Z} (a : t.meet x y z) : t.meet y x z :=
  ⟨⟨a.1.2,a.1.1⟩,fun w m h k => a.2 w m k h⟩
theorem onlyMeet {x y u v : Z} (p : u ∈ t.v) (q : v ∈ t.v)
    (a : t.meet x y u) (b : t.meet x y v) : u=v :=
  t.anti u p v q (b.2 _ p a.1.1 a.1.2) (a.2 _ q b.1.1 b.1.2)

theorem Parent.move (e : Parent t m node p) (a : x<m) (b : y<m) (h : x>y)
    (s : z<m) (r : t.meet (node (p x)) (node y) (node z)) : t.meet (node x) (node y) (node z) := by
  have pos : 0<x := by omega
  have ip := e.ent (p x) ((e.lower _ pos a).trans a)
  exact ⟨⟨t.trans _ (e.ent z s) _ ip _ (e.ent x a) r.1.1 (e.below _ pos a),r.1.2⟩,
    by
      intro w m' wx wy
      obtain ⟨k,l,rfl⟩ := e.all w m'
      have le := e.ord k l y b wy
      exact r.2 _ m' (e.highest _ a _ (by omega) wx) wy⟩

theorem Parent.infimum {x y : ℕ} (e : Parent t m node p) (a : x<m) (b : y<m) :
    t.meet (node x) (node y) (node (joint p x y)) := by
  rcases lt_trichotomy x y with l|rfl|g
  · have h := e.lower y (by omega) b
    rw [joint_r e.lower b l]
    exact flipMeet (e.move b a l (joint_bound p a (h.trans b))
      (flipMeet (e.infimum a (h.trans b))))
  · rw [joint_eq]
    have a' := t.refl _ (e.ent _ a)
    exact ⟨⟨a',a'⟩,fun _ _ h _ => h⟩
  · have h := e.lower x (by omega) a
    rw [joint_l e.lower a g]
    exact e.move a b g (joint_bound p (h.trans a) b) (e.infimum (h.trans a) b)
termination_by x+y
decreasing_by all_goals omega

structure Represents (n : ℕ) (d : Mem) (i : ℕ) (t : T) where
  name : ℕ → Z
  shape : Parent t (dim d i) name (dad n d i)
  col : ∀ k, k<dim d i → t.col (name k) = tint (hue d i k)
  bound : ∀ k, k<dim d i → hue d i k ≤ 2


#print axioms Parent.infimum
end
end TreeTape.Equivalence
