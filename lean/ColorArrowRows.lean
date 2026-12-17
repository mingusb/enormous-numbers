import ColorEcho

namespace TreeColors
noncomputable section
namespace ArrowRows
open PlotScale

def seed (r : Nat) := max 256 (2^r)
def F (x) := repeatOp unit x x
def Q (x) := repeatOp unit (unit x) x
def V (x) := repeatOp F (x-1) (Q x)
def Z (x) := repeatOp Q (x+1) x
def Y (x) := repeatOp F x (Z x)
def step (k : Rate) (x : Nat) := repeatOp unit (k x) x

def fits (x n : Nat) := 256 ≤ x ∧ x ≤ n
def shadows (g a : Rate) :=
  ∀ {x n}, fits x n → g x ≤ a n

theorem huge {d} (h : 256 ≤ d) : 256 ≤ mask d :=
  Nat.le_trans h (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (maskGrowth _))

set_option exponentiation.threshold 600 in
theorem first {r} (b : 2^r ≤ entry) : fits (seed r) entry := by
  have l : 256 ≤ entry :=
    huge (d:=2^512) (Nat.le_trans (by decide : 256 ≤ 512) (Nat.le_of_lt Nat.lt_two_pow_self))
  exact ⟨Nat.le_max_left _ _,Nat.max_le.mpr ⟨l,b⟩⟩

theorem reps {x n j k} (w : fits x n) (l : j ≤ k) :
    repeatOp unit j x ≤ repeatOp unit k n :=
  Calculus.repeatBound (Stair.mono 0) (fun _ h => Nat.le_of_lt (rise h))
    (Nat.le_trans (by decide) w.1) w.2 l

theorem carry {x n m} {k a : Rate} (w : fits x n) (v : shadows k a)
    (z : repeatOp unit (a n) n < m) :
    fits (step k x) m ∧ step k x < m := by
  have d := Nat.lt_of_le_of_lt (reps w (v w)) z
  have g : x+(k x) ≤ step k x :=
    Stair.iterUp (Stair.grows 0) (Nat.le_trans (by decide) w.1) _
  exact ⟨⟨Nat.le_trans w.1 (Nat.le_trans (Nat.le_add_right _ _) g),Nat.le_of_lt d⟩,d⟩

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

theorem long : shadows V Beacons.chain := by
  intro x n h
  have w := h.1
  have t := h.2
  exact Calculus.repeatBound (Stair.mono 1) (fun _ l => Nat.le_of_lt (Stair.grows 1 _ l))
    (Nat.le_trans (by omega : 4 ≤ x) (towards x w)) (program h) (by omega : x-1 ≤ n-1)

theorem deep : shadows Y Echo.depthMax := by
  intro x n h
  have z := folds program towards h (x+1)
  exact Calculus.repeatBound (Stair.mono 1) (fun _ l => Nat.le_of_lt (Stair.grows 1 _ l))
    (Nat.le_trans (by decide) z.1) (programs h) h.2

theorem simple : shadows (fun _ => 1) (fun _ => 1) := fun _ => Nat.le_refl _
theorem count : shadows id id := fun h => h.2
theorem tower : shadows id (fun n => stack n n) :=
  fun w => Nat.le_trans w.2 (group (Nat.le_trans (by decide) (Nat.le_trans w.1 w.2))).1

theorem useFloor {a : Rate} (h : ∀ n, 4 ≤ n → unit n ≤ a n) : shadows unit a :=
  fun w => Nat.le_trans (arrow w) (h _ (Nat.le_trans (by decide) (Nat.le_trans w.1 w.2)))

theorem window : shadows unit Radix.window :=
  useFloor (fun _ h => (group h).2.1)
theorem layers : shadows unit Stair.height :=
  useFloor (fun _ h => (group h).2.2.1)
theorem block : shadows unit Front.gain :=
  useFloor (fun _ h => (group h).2.2.2.1)
theorem stackBound : shadows unit (fun n => Front.speed (Front.gain n)) :=
  useFloor (fun _ h => (group h).2.2.2.2.1)
theorem branching : shadows unit Plans.haul :=
  useFloor (fun _ h => (group h).2.2.2.2.2)

end ArrowRows

end
end TreeColors
