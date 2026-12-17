import ColorBranching

/-! The stack syntax can also be read as instructions for constructing
oracles. This interpretation does not execute a stack program. -/
namespace TreeColors
noncomputable section
namespace Scripts
open Desk OwnCode Relative Blueprints

def meaning (H : Operator) : Cmd → Operator
  | .ask => id
  | .inc => H
  | .call p => fun g => alongTree g (plan g p)
  | .seq p q => fun g => meaning H q (meaning H p g)
  | .loop p => fun g => cap (fun k => repeatOp (meaning H p) k g)
  | _ => id

def menu (H : Operator) (g : Rate) : Nat → Rate
  | 0 => g
  | k+1 => meaning H (decode k) g

def book (H : Operator) : Operator := fun g => cap (menu H g)

theorem out (H p g) : Strict (meaning H p g) (book H g) := by
  have u := upper (menu H g) (Exchange.code p+1)
  rw [menu,back] at u
  exact u

theorem beyond (H g) : Strict (H g) (book H g) := out H .inc g

theorem includes (H g) : Strict g (book H g) := upper (menu H g) 0

theorem keeps {H} (h : ∀ g, Below g (H g)) (p g) : Below g (meaning H p g) := by
  induction p generalizing g with
  | inc => exact h g
  | seq p q a b => exact (a g).trans (b (meaning H p g))
  | call p => exact (every g (plan g p)).1
  | loop p ih => exact (upper (fun k => repeatOp (meaning H p) k g) 0).1
  | _ => exact identity g

theorem beyondLoop (H p k g) :
    Strict (repeatOp (meaning H p) k g) (book H g) :=
  (upper (fun i => repeatOp (meaning H p) i g) k).trans (out H (.loop p) g)

theorem beyondFinite (H k g) : Strict (repeatOp H k g) (book H g) :=
  beyondLoop H .inc k g

def nested : Nat → Cmd
  | 0 => .inc
  | k+1 => .loop (nested k)

theorem nesting (H k g) :
    Strict (meaning H (nested k) g) (meaning H (nested (k+1)) g) := by
  exact upper (fun i => repeatOp (meaning H (nested k)) i g) 1

theorem recovers (H g x) : book H g (x*2*2) = g x := by
  unfold book cap
  rw [evenRow,show x*2 = slot 0 x by rfl,readWeave]
  rfl

end Scripts

end
end TreeColors
