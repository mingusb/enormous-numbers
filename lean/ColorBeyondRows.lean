import ColorSelfTest

/-! A single numerical oracle contains the old oracle and every finite
level of its diagonal extension. Each finite level provably misses it. -/
namespace TreeColors
open Classical
noncomputable section
namespace OwnCode
open Desk Exchange Cmd

def newRow (f : Rate) (i : Nat) :=
  if i%2=0 then f (i/2) else bit f (i/2)

theorem evenRow (f x) : newRow f (x*2) = f x := by simp [newRow]
theorem oddRow (f x) : newRow f (x*2+1) = bit f x := by
  rw [newRow,ite_eq_right (by omega),show (x*2+1)/2 = x by omega]

def odd := seq (raise inc) inc
theorem oddCall (f x) : Solves f odd x (x*2+1) := .seq (timesTwo _ _) .inc

def uniform (f : Rate) (p : Cmd) (g : Rate) := ∀ i, Solves f p i (g i)

theorem newRowStrict (f p) : ¬ uniform f p (newRow f) := by
  intro h
  let q := seq odd p
  have t := h (code q * 2 + 1)
  rw [oddRow] at t
  exact diagonal f q (.seq (oddCall _ _) t)

def slot : Nat → Rate
  | 0, x => x*2
  | k+1, x => slot k x*2+1

theorem uniqueSlot {k j x y} (h : slot k x = slot j y) : k=j ∧ x=y := by
  induction k generalizing j with
  | zero => cases j <;> simp only [slot] at h <;> omega
  | succ k ih =>
    cases j with
    | zero => simp only [slot] at h;omega
    | succ j =>
      rw [slot,slot] at h
      have a := ih (j:=j) (by omega)
      omega

def weave (F : Nat → Rate) (i : Nat) :=
  if w : ∃ t : Nat × Nat, slot t.1 t.2 = i then F (choose w).1 (choose w).2
  else 0

theorem readWeave (F k x) : weave F (slot k x) = F k x := by
  have w : ∃ t : Nat × Nat, slot t.1 t.2 = slot k x := ⟨(k,x),rfl⟩
  rw [weave,dite_eq_left w]
  obtain ⟨a,b⟩ := uniqueSlot (choose_spec w)
  rw [a,b]

def pin : Nat → Cmd
  | 0 => raise inc
  | k+1 => seq (pin k) odd

theorem locate (f k x) : Solves f (pin k) x (slot k x) := by
  induction k with
  | zero => exact timesTwo _ _
  | succ k ih => exact .seq ih (oddCall _ _)

theorem projects {f p F} (h : uniform f p (weave F)) (k) :
    uniform f (seq (pin k) p) (F k) := by
  intro x
  have e := h (slot k x)
  rw [readWeave] at e
  exact .seq (locate _ _ _) e

def stages (g : Rate) (k : Nat) := repeatOp newRow k g
def all (g : Rate) := weave (stages g)

theorem fixedLevel (g k p) : ¬ uniform (stages g k) p (all g) := by
  intro e
  exact newRowStrict _ _ (projects (F:=stages g) e (k+1))

theorem explicitFailure (g k p) :
    ∃ i, ¬ Solves (stages g k) p i (all g i) := by
  let q := seq odd (seq (pin (k+1)) p)
  let x := code q
  refine ⟨slot (k+1) (x*2+1),?_⟩
  rw [all,readWeave]
  change ¬Solves _ _ _ (newRow (stages g k) _)
  rw [oddRow]
  intro h
  exact diagonal _ q (.seq (oddCall _ _) (.seq (locate _ _ _) h))

end OwnCode

end
end TreeColors
