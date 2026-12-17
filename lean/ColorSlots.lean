import ColorRingFlow

/-! A binary expression needs one slot for each currently live result.
A parent overwrites a child's slot. Either subtree may be evaluated first. -/
namespace TreeColors
noncomputable section
namespace Slots
open Desk

inductive Expr where
  | tip
  | pair (a b : Expr)
open Expr

inductive Fits : Expr → Nat → Prop where
  | leaf {k} : 0 < k → Fits tip k
  | first {a b k} : Fits a k → Fits b (k-1) → Fits (pair a b) k
  | second {a b k} : Fits b k → Fits a (k-1) → Fits (pair a b) k

def need : Expr → Nat
  | tip => 1
  | pair a b =>
    if need a = need b then need a+1 else max (need a) (need b)

theorem positive (t : Expr) : 0 < need t := by
  induction t with
  | tip => exact Nat.zero_lt_one
  | pair a b ha hb => rw [need];split <;> omega

theorem exactNeed (t : Expr) (k) : Fits t k ↔ need t ≤ k := by
  induction t generalizing k with
  | tip =>
    exact ⟨fun p => by cases p with | leaf h => exact h, Fits.leaf⟩
  | pair a b u v =>
    have g := positive a
    have j := positive b
    rw [need]
    constructor
    · intro p
      cases p with
      | first l r =>
        have x := (u _).mp l
        have y := (v _).mp r
        split <;> omega
      | second r l =>
        have x := (u _).mp l
        have y := (v _).mp r
        split <;> omega
    intro p
    by_cases h : need b ≤ need a
    · apply Fits.first ((u _).mpr _) ((v _).mpr _) <;> split at p <;> omega
    apply Fits.second ((v _).mpr _) ((u _).mpr _) <;> split at p <;> omega

def branch (f : Rate) (n : Nat) (p : Cmd) (d i : Nat) :=
  ∃ k s, Run f p [n,d,i] ((k+1)::s)

inductive Draws (f : Rate) (n : Nat) (p : Cmd) : Nat → Nat → Expr → Prop where
  | leaf {d i} : ¬ branch f n p d i → Draws f n p d i tip
  | pair {d i a b} : branch f n p d i →
      Draws f n p (d+1) (2*i) a → Draws f n p (d+1) (2*i+1) b →
      Draws f n p d i (.pair a b)

theorem determined {f n p d i a} (h : Draws f n p d i a) :
    ∀ {b}, Draws f n p d i b → a = b := by
  induction h with
  | leaf h =>
    intro b z
    cases z with
    | leaf => rfl
    | pair e => exact False.elim (h e)
  | pair h _ _ l r =>
    intro b z
    cases z with
    | leaf e => exact False.elim (e h)
    | pair _ w t => rw [l w,r t]

def complete (f n k) :=
  ∀ p t, depth p ≤ 2*n → Draws f n p 0 0 t → Fits t k
def price (f n) := minimum (complete f n)

theorem enough (f n) :
    complete f n (price f n) ∧ ∀ k, complete f n k → price f n ≤ k := by
  let S (p : Cmd) (m : Nat) := ∃ a, Draws f n p 0 0 a ∧ need a = m
  have e (p x y) : S p x → S p y → x = y := by
    rintro ⟨a,u,rfl⟩ ⟨b,v,rfl⟩
    rw [determined u v]
  obtain ⟨b,j⟩ := Machine.boundOn (pool (2*n)) S e
  apply minimumSpec
  exact ⟨b,fun p t w h => (exactNeed t b).mpr (j p (covers w) _ ⟨t,h,rfl⟩)⟩

def full : Nat → Expr
  | 0 => tip
  | k+1 => pair (full k) (full k)

theorem fullNeed (k) : need (full k) = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [full,need,ih]

def test (p : Cmd) := Cmd.seq (.call p) (.seq .swap .sub)

theorem opens {n f p v} (a : Solves f p n v) (d i) :
    branch f n (test p) d i ↔ d < v := by
  have r : Run f (test p) [n,d,i] [v-d,i] :=
    .seq (.call a) (.seq .swap .sub)
  constructor
  · rintro ⟨k,s,u⟩
    have e := (List.cons.inj (unique r u)).1
    omega
  intro h
  refine ⟨v-d-1,[i],?_⟩
  rw [show v-d-1+1=v-d by omega]
  exact r

theorem generate {n f p v} (a : Solves f p n v)
    (k d i) (h : d+k=v) : Draws f n (test p) d i (full k) := by
  induction k generalizing d i with
  | zero => exact .leaf (fun u => (Nat.not_lt_of_ge (by omega)) ((opens a d i).mp u))
  | succ k ih =>
    exact .pair ((opens a d i).mpr (by omega)) (ih _ _ (by omega)) (ih _ _ (by omega))

theorem strict : Summit.Lift price := by
  intro f n h p v l a
  have u := (enough f n).1 _ _ (by simp only [test,depth];omega)
    (generate a v 0 0 (by omega))
  have k := (exactNeed _ _).mp u
  rwa [fullNeed] at k

end Slots

end
end TreeColors
