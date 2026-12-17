import ColorClocks

namespace TreeColors
namespace Heaps

def nim : List Nat → Nat
  | [] => 0
  | x::xs => x ^^^ nim xs

inductive Move : List Nat → List Nat → Prop where
  | first {x y : Nat} {l} : y < x → Move (x::l) (y::l)
  | rest {x a b} : Move a b → Move (x::a) (x::b)

theorem half (x y : Nat) : (x ^^^ y)/2 = x/2 ^^^ y/2 :=
  Nat.xor_div_two_pow (n:=1)

theorem parity (x y : Nat) : (x ^^^ y)%2 = (x+y)%2 := by
  rw [show (x ^^^ y)%2 = x%2 ^^^ y%2 from Nat.xor_mod_two_pow (n:=1),
    Nat.add_mod x y 2]
  rcases Nat.mod_two_eq_zero_or_one x with a|a <;>
    rcases Nat.mod_two_eq_zero_or_one y with b|b <;> rw [a,b] <;> decide

theorem small (x y : Nat) : x ^^^ y ≤ x+y := by
  by_cases h : x+y=0
  · rw [show x=0 by omega,show y=0 by omega];decide
  have a := small (x/2) (y/2)
  rw [← half] at a
  have b := parity x y
  omega
termination_by x+y
decreasing_by omega

theorem reduce (x y t : Nat) (h : t < x ^^^ y) :
    (t ^^^ y) < x ∨ (x ^^^ t) < y := by
  by_cases e : t/2 < (x ^^^ y)/2
  · rw [half] at e
    have g := reduce (x/2) (y/2) (t/2) e
    rw [← half,← half] at g
    omega
  have a := parity x y
  have v := half x y
  have b := parity t y
  have c := parity x t
  have tx : t/2 = x/2 ^^^ y/2 := by omega
  have p := half t y
  rw [tx,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at p
  have q := half x t
  rw [tx,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at q
  rw [Nat.add_mod x y 2] at a
  rw [Nat.add_mod t y 2] at b
  rw [Nat.add_mod x t 2] at c
  rcases Nat.mod_two_eq_zero_or_one x with dx|dx <;>
    rcases Nat.mod_two_eq_zero_or_one y with dy|dy <;> omega
termination_by x+y+t
decreasing_by have := small x y;omega

theorem changeNim {a b} (h : Move a b) : nim a ≠ nim b := by
  induction h with
  | @first x y l w =>
    intro z
    have e := congrArg (fun v => v ^^^ nim l) z
    simp only [nim,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e
    omega
  | @rest x a b _ ih =>
    intro z
    have e := congrArg (fun v => x ^^^ v) z
    simp only [nim,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at e
    exact ih e

theorem reach (a : List Nat) (t) (h : t < nim a) :
    ∃ b, Move a b ∧ nim b = t := by
  induction a generalizing t with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x l ih =>
    rcases reduce x (nim l) t h with e|e
    · exact ⟨_,.first e,by rw [nim,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]⟩
    obtain ⟨b,w,g⟩ := ih _ e
    exact ⟨_,.rest w,by rw [nim,g,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

theorem drops {a b} (h : Move a b) : b.sum < a.sum := by
  induction h with
  | first w => simpa only [List.sum_cons] using Nat.add_lt_add_right w _
  | rest _ ih => simpa only [List.sum_cons] using Nat.add_lt_add_left ih _

def loses (l : List Nat) : Prop := ∀ b, (h : Move l b) → ¬ loses b
termination_by l.sum
decreasing_by exact drops h

theorem bouton (l) : loses l ↔ nim l = 0 := by
  rw [loses]
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    obtain ⟨b,w,e⟩ := reach l 0 (Nat.pos_of_ne_zero g)
    exact h b w ((bouton b).2 e)
  intro h b w z
  exact changeNim w (h.trans ((bouton b).1 z).symm)
termination_by l.sum
decreasing_by all_goals exact drops w

end Heaps
end TreeColors
