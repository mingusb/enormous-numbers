import ColorMortality

namespace TreeColors
noncomputable section
namespace Vanish
open MatchBox

def digit : Sign → Nat
  | .bar => 1
  | .tick => 2
  | .start => 3
  | .stop => 4
  | .ink none => 5
  | .ink (some i) => i+6

def width (n : Nat) (u : Strip) := (n+7)^u.length
def number (n : Nat) : Strip → Nat
  | [] => 0
  | a::u => digit a + (n+7)*number n u

def Good (n : Nat) (u : Strip) := ∀ a ∈ u, a ∈ alphabet n

theorem inject {a b} (e : digit a = digit b) : a = b := by
  cases a <;> cases b
  all_goals try (rename_i u v; cases u; all_goals cases v)
  all_goals try (rename_i w; cases w)
  all_goals simp [digit] at e ⊢ <;> omega

theorem range {n a} (h : a ∈ alphabet n) : 0 < digit a ∧ digit a < n+7 := by
  simp only [alphabet,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    List.mem_range] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl)|⟨i,l,rfl⟩ <;> simp [digit] <;> omega

theorem join (n : Nat) (u v : Strip) :
    number n (u++v) = number n u + width n u * number n v := by
  induction u with
  | nil => simp [number,width]
  | cons a u ih =>
    simp only [List.cons_append,number,ih,width,List.length_cons,Nat.pow_succ',
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem bound {n u} (h : Good n u) : number n u < width n u := by
  induction u with
  | nil => exact Nat.zero_lt_one
  | cons a u ih =>
    have m := range (h a List.mem_cons_self)
    have v := Nat.mul_le_mul_left (n+7) (ih (fun _ t => h _ (List.mem_cons_of_mem _ t)))
    change (n+7)*(number n u+1) ≤ (n+7)*width n u at v
    rw [Nat.mul_add, Nat.mul_one] at v
    change _ < (n+7)^(u.length+1)
    rw [number,Nat.pow_succ']
    unfold width at v
    omega

theorem unique {n u v} (a : Good n u) (b : Good n v)
    (e : number n u = number n v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons d v =>
      have h := range (b _ List.mem_cons_self)
      rw [number,number] at e
      omega
  | cons c u ih =>
    have h := range (a _ List.mem_cons_self)
    cases v with
    | nil => rw [number,number] at e; omega
    | cons d v =>
      have l := range (b _ List.mem_cons_self)
      rw [number,number] at e
      have m := congrArg (fun t => t % (n+7)) e
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.2,Nat.mod_eq_of_lt l.2] at m
      have q := inject m
      subst d
      have z := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+7) (Nat.add_left_cancel e)
      have g := ih (fun _ t => a _ (List.mem_cons_of_mem _ t))
        (fun _ t => b _ (List.mem_cons_of_mem _ t)) z
      rw [g]

end Vanish

end
end TreeColors
