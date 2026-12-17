import ColorCells

namespace TreeColors
noncomputable section
namespace Cells
open Cell

def wake : Cell → Cell
  | base => sweep
  | idle k => head k
  | c => c

def front (l c r : Cell) : Cell :=
  match c with
  | head 0 => fuel
  | head (k+1) => if r = fuel then idle k else head k
  | sweep => blank
  | _ => match l with
    | head (k+1) => if c = fuel then head (k+1) else fuel
    | sweep => if c = fuel then sweep else c
    | _ => if r = head 0 then wake c else c

def rule (n : Nat) : Rule := fun t =>
  if t ∈ Vanish.triples (alphabet n) then front t.1 t.2.1 t.2.2 else blank

def Quiet (c : Cell) := c ≠ sweep ∧ ∀ k, c ≠ head k
def Good (n : Nat) (w : Tape) := ∀ i, w i ∈ alphabet n

theorem member {n c} : c ∈ alphabet n ↔ match c with
    | idle i | head i => i ≤ 2*n
    | _ => True := by
  cases c <;> simp [alphabet,Nat.lt_succ_iff]

theorem ok {n a b c} (p : a ∈ alphabet n) (q : b ∈ alphabet n) :
    front a b c ∈ alphabet n := by
  rw [member] at p q
  cases b <;> first | (rename_i k;cases k) | skip
  all_goals cases a <;> first | (rename_i k; cases k) | skip
  all_goals simp only [front] <;> (try split) <;> simp [wake,member] at * <;> omega

theorem ruleOK (n : Nat) :
    rule n (blank,blank,blank) = blank ∧
    Limited (Vanish.triples (alphabet n)) (alphabet n) (rule n) := by
  constructor
  · unfold rule;split <;> rfl
  intro u
  unfold rule
  constructor
  · intro t
    rw [ite_eq_left t]
    obtain ⟨a,x,g⟩ := List.mem_flatMap.mp t
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp g
    obtain ⟨b,y,h⟩ := List.mem_flatMap.mp m
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact ok x y
  exact fun m => ite_eq_right m

theorem localAt {n w} (h : Good n w) (i) :
    tick (rule n) w i = front (w (i-1)) (w i) (w (i+1)) :=
  ite_eq_left (Vanish.triple (h _) (h _) (h _))

theorem passive {a b c} (l : Quiet a) (s : Quiet b) :
    front a b c = if c = head 0 then wake b else b := by
  cases b <;> cases a <;> simp [Quiet,front] at *

end Cells

end
end TreeColors
