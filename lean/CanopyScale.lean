import CanopyIteration

/-! A finite-arithmetic comparison scale for the final construction.
It has no tests of accessibility and does not use the network oracle.
At each type, select a member by the first member's own numerical
answer after the remaining arguments have been supplied. -/

namespace Canopy.Witness
open TreeColors
noncomputable section

def Index : Nat → Type
  | 0 => Nat
  | d+1 => Index d → Index d

def select : (d : Nat) → (Nat → Index d) → Index d
  | 0, f => f (f 0)
  | d+1, f => fun x => select d (fun i => f i x)

def jump (d : Nat) : Index (d+2) :=
  fun f x => select d (fun i => repeatOp (α:=Index d) f (i+1) x)

def base (g : Scale) : (d : Nat) → Index (d+1)
  | 0 => g
  | d+1 => jump d

def result (g : Scale) (x : Nat) : (d : Nat) → Index d → Nat
  | 0, k => k
  | 1, f => f x
  | d+2, f => result g x (d+1) (f (base g d))

def row (g : Scale) (x d : Nat) := result g x (d+1) (base g d)

def diagonalAt (g : Scale) (x : Nat) := row g x (g x)

theorem row0 (g x) : row g x 0 = g x := rfl

theorem row1 (g x) : row g x 1 = repeatOp g (g x+1) x := rfl

theorem row2 (g x) :
    row g x 2 = repeatOp (fun h y => repeatOp h (h y+1) y) (row g x 1+1) g x := rfl

end
end Canopy.Witness
