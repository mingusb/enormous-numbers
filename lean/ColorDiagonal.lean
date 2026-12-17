import TreeColors

/-!
# Diagonal jumps on growth functions

A parameter selects the number of levels *and* how many times the
operation that constructs the hierarchy is itself repeated.
-/

namespace TreeColors
open Classical
noncomputable section

theorem twinSelf (a : Tree) : twin a a := by
  induction a with
  | mk _ f ih =>
    rw [twin]
    exact ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩

theorem twinFlip {a b : Tree} (h : twin a b) : twin b a := by
  induction a generalizing b with
  | mk _ f ih =>
    cases b with
    | mk _ g =>
      rw [twin] at h ⊢
      constructor
      · intro j
        obtain ⟨i,r⟩ := h.2 j
        exact ⟨i,ih i r⟩
      intro i
      obtain ⟨j,r⟩ := h.1 i
      exact ⟨j,ih i r⟩

theorem twinChain {a b c : Tree} (h : twin a b) (l : twin b c) : twin a c := by
  induction a generalizing b c with
  | mk _ f ih =>
    cases b with
    | mk _ g =>
      cases c with
      | mk _ p =>
        rw [twin] at h l ⊢
        constructor
        · intro i
          obtain ⟨j,r⟩ := h.1 i
          obtain ⟨k,s⟩ := l.1 j
          exact ⟨k,ih i r s⟩
        intro k
        obtain ⟨j,s⟩ := l.2 k
        obtain ⟨i,r⟩ := h.2 j
        exact ⟨i,ih i r s⟩

theorem descend {a : Tree} {n : Nat} (h : twin a (stair n)) {i : Nat} (l : i < n) :
    edge (stair i) a := by
  cases a with
  | mk _ f =>
    rw [stair,twin] at h
    obtain ⟨j,u⟩ := h.2 ⟨i,l⟩
    exact ⟨j,twinFlip u⟩

theorem stepDown {a b : Tree} {n : Nat} (h : twin a (stair n)) (l : edge b a) :
    ∃ i < n, twin b (stair i) := by
  cases a with
  | mk _ f =>
    obtain ⟨j,r⟩ := l
    rw [stair,twin] at h
    obtain ⟨i,t⟩ := h.1 j
    exact ⟨i.val,i.isLt,twinChain r t⟩

/-- A player can force the other side to descend one step at a time. -/
theorem distinguish {d i k : Nat} {s t : Scene} (a : twin (s 0) (stair d))
    (b : twin (t 0) (stair i)) (l : i < d) (p : 0 < k) :
    color d k s ≠ color d k t := by
  induction d generalizing i k s t with
  | zero => omega
  | succ d ih =>
    intro eq
    obtain ⟨y,r⟩ := reply eq (stair d)
    have cell := congrFun (congrFun (sameBoard r) ⟨0,by omega⟩) ⟨1,by omega⟩
    have step : edge y (t 0) ↔ edge (stair d) (s 0) := Iff.of_eq (congrArg Prod.snd cell)
    obtain ⟨j,u,v⟩ := stepDown b (step.mpr (descend a (by omega)))
    exact ih (s:=add (stair d) s) (t:=add y t) (twinSelf _) v
      (show j<d by omega) (Nat.succ_pos k) r.symm

theorem maskGrowth (d : Nat) : 2^d ≤ mask d := by
  apply bitBound
  intro i l eq
  exact distinguish (s:=fun _ => stair d) (t:=fun _ => stair i)
    (twinSelf _) (twinSelf _) l (k:=1) (by decide) eq.symm

abbrev Rate := Nat → Nat
abbrev Operator := Rate → Rate

def repeatOp {α : Type} (T : α → α) : Nat → α → α
  | 0,x => x
  | n+1,x => T (repeatOp T n x)

/-- Repeat a numerical rule, using the input to determine the length. -/
def promote (f : Rate) (n : Nat) := repeatOp f (n+2) n

/-- A rule for creating new operators. The number of applications of
T depends on f's own output. Feed the resulting function its own value. -/
def jump (T : Operator) (f : Rate) (n : Nat) :=
  let g := repeatOp T (f n) f
  g (g n)

/-- Repeat the operator transformation itself. -/
def stage (r : Nat) : Operator := repeatOp jump r promote

def diagonal (f : Rate) (n : Nat) := stage (f n) f n

def secondEntry := diagonal mask (2^512)

def Grows (f : Rate) := ∀ n, 2^n ≤ f n
def Improves (T : Operator) := ∀ f, Grows f → ∀ n, f n < T f n

theorem rises {f : Rate} (h : Grows f) (n : Nat) : n < f n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (h n)

theorem longer {f : Rate} (h : Grows f) (n : Nat) {i j : Nat} (l : i ≤ j) :
    repeatOp f i n ≤ repeatOp f j n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (rises h _))

theorem promotion : Improves promote := by
  intro f h n
  have l := longer h n (show 2 ≤ n+2 by omega)
  exact Nat.lt_of_lt_of_le (rises h (f n)) l

theorem retained {T : Operator} (t : Improves T) {f : Rate} (h : Grows f) (k : Nat) :
    Grows (repeatOp T k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact fun n => Nat.le_trans (ih n) (Nat.le_of_lt (t _ ih n))

theorem climb {T : Operator} (t : Improves T) {f : Rate} (h : Grows f) (n : Nat)
    {i j : Nat} (l : i ≤ j) : repeatOp T i f n ≤ repeatOp T j f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t _ (retained t h _) n))

theorem overtake {T : Operator} (t : Improves T) {f : Rate} (h : Grows f)
    {n k : Nat} (l : k ≤ f n) : repeatOp T k f n < jump T f n :=
  Nat.lt_of_le_of_lt (climb t h n l) (rises (retained t h (f n)) _)

theorem jumpWorks {T : Operator} (t : Improves T) : Improves (jump T) :=
  fun _ h _ => overtake t h (Nat.zero_le _)

theorem everyStage (r : Nat) : Improves (stage r) := by
  induction r with
  | zero => exact promotion
  | succ r ih => exact jumpWorks ih

theorem stageOrder {f : Rate} (h : Grows f) (n : Nat) {i j : Nat} (l : i ≤ j) :
    stage i f n ≤ stage j f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step l ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (overtake (everyStage _) h
      (show 1 ≤ f n from Nat.lt_of_le_of_lt (Nat.zero_le _) (rises h n))))

/-- Uniform dominance. The crossed thresholds apply to every fixed stage
and every fixed iteration count simultaneously. -/
theorem dominatesLevels {f : Rate} (h : Grows f) (n r k : Nat)
    (a : r ≤ n) (b : k ≤ n) :
    repeatOp (stage r) k f n < diagonal f n :=
  Nat.lt_of_lt_of_le (overtake (everyStage r) h (Nat.le_trans b (Nat.le_of_lt (rises h n))))
    (stageOrder h n (show r+1 ≤ f n by have := rises h n; omega))

theorem growsAgain {f : Rate} (h : Grows f) (n : Nat) : f n < diagonal f n :=
  everyStage (f n) f h n

set_option exponentiation.threshold 600 in
theorem secondWins : entry < secondEntry := growsAgain maskGrowth (2^512)

end
end TreeColors
