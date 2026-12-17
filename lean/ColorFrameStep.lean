import ColorSignal

namespace TreeColors
noncomputable section
namespace Cells
open Cell

abbrev Wing := Nat → Cell

def frame (p : Int) (l : Wing) (c : Cell) (r : Wing) : Tape := fun i =>
  if i < p then l (p-i-1).toNat else if i = p then c else r (i-p-1).toNat
def cons (c : Cell) (l : Wing) : Wing
  | 0 => c
  | i+1 => l i
def tail (l : Wing) : Wing := fun i => l (i+1)
def left (p : Int) (i : Nat) := p-1-(i : Int)
def right (p : Int) (i : Nat) := p+1+(i : Int)

theorem atLeft (p l c r i) : frame p l c r (left p i) = l i := by
  unfold frame left
  rw [ite_eq_left (by omega : p-1-(i : Int)<p),show (p-(p-1-i)-1).toNat=i by omega]

theorem atHead (p l c r) : frame p l c r p = c := by simp [frame]

theorem atRight (p l c r i) : frame p l c r (right p i) = r i := by
  unfold frame right
  rw [ite_eq_right (by omega : ¬ p+1+(i : Int)<p),
    ite_eq_right (by omega : p+1+(i : Int) ≠ p),show (p+1+i-p-1).toNat=i by omega]

theorem ext {x : Tape} {p l c r} (a : ∀ i, x (left p i) = l i)
    (b : x p = c) (d : ∀ i, x (right p i) = r i) : x = frame p l c r := by
  funext i
  unfold frame
  split
  · exact (congrArg x (show i = left p (p-i-1).toNat by unfold left; omega)).trans (a _)
  split
  · subst i; exact b
  exact (congrArg x (show i = right p (i-p-1).toNat by unfold right; omega)).trans (d _)

theorem shiftLeft (p l a c r) :
    frame p (cons a l) c r = frame (p-1) l a (cons c r) := by
  apply ext
  · intro i
    rw [show left (p-1) i = left p (i+1) by unfold left; omega,atLeft]; rfl
  · rw [show p-1 = left p 0 by unfold left;omega,atLeft]; rfl
  intro i
  cases i with
  | zero => rw [show right (p-1) 0 = p by unfold right;omega,atHead]; rfl
  | succ i => rw [show right (p-1) (i+1) = right p i by unfold right;omega,atRight]; rfl

theorem shiftRight (p l c a r) :
    frame p l c (cons a r) = frame (p+1) (cons c l) a r := by
  have h := shiftLeft (p+1) l c a r
  rw [show p+1-1=p by omega] at h
  exact h.symm

def Safe (n : Nat) (l : Wing) := ∀ i, l i ∈ alphabet n ∧ Quiet (l i)
theorem good {n l r c} (p) (a : Safe n l) (b : c ∈ alphabet n) (d : Safe n r) :
    Good n (frame p l c r) := by
  intro z;unfold frame
  split
  · exact (a _).1
  split
  · exact b
  exact (d _).1

theorem pulse {n l r c} (p) (a : Safe n l) (b : c ∈ alphabet n) (d : Safe n r) :
    tick (rule n) (frame p l c r) =
    frame p (cons (front (l 1) (l 0) c) (tail l))
      (front (l 0) c (r 0)) (cons (front c (r 0) (r 1)) (tail r)) := by
  have h := good p a b d
  apply ext
  · intro i
    rw [localAt h,atLeft,show left p i-1 = left p (i+1) by unfold left;omega,atLeft]
    cases i with
    | zero => rw [show left p 0+1=p by unfold left;omega,atHead];rfl
    | succ i =>
      rw [show left p (i+1)+1=left p i by unfold left;omega,atLeft,
        passive (a _).2 (a _).2,ite_eq_right ((a _).2.2 0)]
      rfl
  · rw [localAt h,atHead,show p-1=left p 0 by unfold left;omega,
      show p+1=right p 0 by unfold right;omega,atLeft,atRight]
  intro i
  rw [localAt h,atRight,show right p i+1 = right p (i+1) by unfold right;omega,atRight]
  cases i with
  | zero => rw [show right p 0-1=p by unfold right;omega,atHead];rfl
  | succ i =>
    rw [show right p (i+1)-1 = right p i by unfold right;omega,atRight,
      passive (d _).2 (d _).2,ite_eq_right ((d _).2.2 0)]
    rfl

end Cells

end
end TreeColors
