import ColorFrameStep

namespace TreeColors
noncomputable section
namespace Cells
open Cell Rewrite

def space : Wing := fun _ => blank
def pending : List Nat → Wing
  | [] => cons base space
  | k::s => cons (idle k) (pending s)
def marks : Nat → Wing
  | 0 => space
  | b+1 => cons fuel (marks b)

def Within (n : Nat) (s : List Nat) := ∀ k ∈ s, k ≤ 2*n
def board (p : Int) (k : Nat) (s : List Nat) (b : Nat) :=
  frame p (pending s) (head k) (marks b)
def clean (p : Int) (b : Nat) := frame p space sweep (marks b)
def resume (p : Int) (s : List Nat) (b : Nat) := match s with
  | [] => clean p b
  | k::s => board p k s b

theorem safe0 (n) : Safe n space := fun _ => by simp [space,alphabet,Quiet]

theorem safeCons {n c l} (p : c ∈ alphabet n) (q : Quiet c) (h : Safe n l) :
    Safe n (cons c l) := by
  intro i
  cases i with
  | zero => exact ⟨p,q⟩
  | succ i => exact h i

theorem safeL {n s} (q : Within n s) : Safe n (pending s) := by
  induction s with
  | nil => exact safeCons (by simp [alphabet]) (by simp [Quiet]) (safe0 n)
  | cons k s ih =>
    obtain ⟨l,h⟩ := List.forall_mem_cons.mp q
    exact safeCons (member.mpr l) (by simp [Quiet]) (ih h)

theorem safeR (n b) : Safe n (marks b) := by
  induction b with
  | zero => exact safe0 n
  | succ b ih => exact safeCons (by simp [alphabet]) (by simp [Quiet]) ih

theorem extWing (l : Wing) : cons (l 0) (tail l) = l := by
  funext i;cases i <;> rfl

theorem active (p k s b) : board p k s b ≠ dead := by
  intro e
  have w := congrFun e p
  rw [board,atHead] at w
  cases w

theorem headFits {n k : Nat} (a : k ≤ 2*n) : head k ∈ alphabet n := member.mpr a

theorem zeroStep {n s} (h : Within n s) (p b) :
    Move (rule n) (board p 0 s b) (resume (p-1) s (b+1)) := by
  refine ⟨active _ _ _ _,?_⟩
  have l := safeL h
  have r := safeR n b
  rw [board,pulse p l (headFits (Nat.zero_le _)) r,
    passive (l _).2 (l _).2,ite_eq_left rfl]
  have z : front (head 0) (marks b 0) (marks b 1) = marks b 0 := by
    have m := (r 0).2
    have t := (r 1).2.2 0
    generalize marks b 0 = c at m ⊢
    cases c <;> simp [front,t,Quiet] at *
  rw [z,extWing,shiftLeft]
  cases s <;> rfl

theorem spawn {n s k} (u : k+1 ≤ 2*n) (h : Within n s) (p) :
    Move (rule n) (board p (k+1) s 0) (board p k s 1) := by
  refine ⟨active _ _ _ _,?_⟩
  have l := safeL h
  rw [board,pulse p l (headFits u) (safeR _ _),passive (l _).2 (l _).2,
    ite_eq_right (by simp : head (k+1) ≠ head 0),extWing]
  rfl

theorem split {n s k} (u : k+1 ≤ 2*n) (h : Within n s) (p b) :
    Move (rule n) (board p (k+1) s (b+1)) (board (p+1) (k+1) (k::s) b) := by
  refine ⟨active _ _ _ _,?_⟩
  have l := safeL h
  rw [board,pulse p l (headFits u) (safeR _ _),passive (l _).2 (l _).2,
    ite_eq_right (by simp : head (k+1) ≠ head 0),extWing,shiftRight]
  rfl

theorem live (p b) : clean p b ≠ dead := by
  intro e
  have w := congrFun e p
  rw [clean,atHead] at w
  cases w

theorem erase (n p b) : Path (Move (rule n)) (b+1) (clean p b) dead := by
  have u : cons blank space = space := by funext i;cases i <;> rfl
  induction b generalizing p with
  | zero =>
    refine .via (b:=dead) ⟨live _ _,?_⟩ .stay
    rw [clean,pulse p (safe0 n) (by simp [alphabet]) (safeR _ _)]
    have r : frame p space blank space = dead := by
      funext i; simp [frame,space,dead]
    change frame p (cons blank space) blank (cons blank space) = dead
    rwa [u]
  | succ b ih =>
    refine .via ⟨live _ _,?_⟩ (ih (p+1))
    rw [clean,pulse p (safe0 n) (by simp [alphabet]) (safeR _ _),shiftRight]
    change frame (p+1) (cons blank (cons blank space)) sweep (marks b) = _
    rw [u,u];rfl

end Cells

end
end TreeColors
