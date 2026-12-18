import ClockCensus

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

theorem many : 2 ≤ depth := by decide

theorem enumeration (l : List Op) (d : Nat) :
    (Dovetail.words l d).length = l.length^d := by
  induction d with
  | zero => rw [Nat.pow_zero]; rfl
  | succ n ih =>
    rw [Dovetail.words, fixedLength _ _ (Dovetail.words l n).length
      (fun _ => List.length_map _), ih, Nat.pow_succ, Nat.mul_comm]

theorem alphabetDef : alphabet = operations (pools level) := rfl
theorem depthDef : depth = 2^level := rfl
theorem pagesDef : pages = Dovetail.words alphabet depth := rfl
theorem minusDef : width = allocation pages := rfl

theorem eqAux (xs : List (List Op)) : allocation xs = 1 + (xs.map request).sum := rfl

theorem widthDef : width = 1 + (pages.map request).sum := minusDef.trans (eqAux pages)

attribute [local irreducible] alphabet pools pages width depth

def allowance (d : Nat) := 10^((4*d)*d)

theorem alphabetSize (i d : Nat) (hd : d = 2^i) (h : 1 ≤ d) :
    (operations (pools i)).length ≤ 10^(4*d) := by
  have budget : ∀ t : Nat, 9 ≤ t → 339 + 16*t + 5*t^2 ≤ 10^2 * (t+1)^2 := by
    intro t ht
    rw [Nat.pow_two, Nat.pow_two (t+1), Nat.mul_add (t+1), Nat.add_mul, Nat.mul_one,
      Nat.one_mul, show (10:Nat)^2 = 100 by decide]
    omega
  have scaleTypes : types (pools i) + 1 = 10^d := by rw [hd]; exact typesCount i
  have hp : 10 ≤ 10^d := Nat.le_trans (by decide : 10 ≤ 10^1) (Nat.pow_le_pow_right (by decide) h)
  have q := budget (types (pools i)) (by omega)
  rw [scaleTypes, ← Nat.pow_mul, ← Nat.pow_add] at q
  rw [population]
  exact Nat.le_trans q (Nat.pow_le_pow_right (by decide) (by omega))

theorem totalBound (i d : Nat) (hd : d = 2^i) (h : 1 ≤ d) :
    (operations (pools i)).length^d ≤ allowance d := by
  rw [allowance, Nat.pow_mul]
  exact Nat.pow_le_pow_left (alphabetSize i d hd h) d

theorem forAlphabet (l : List Op) (i d : Nat) (e : l = operations (pools i)) (hd : d = 2^i)
    (h : 1 ≤ d) : l.length^d ≤ allowance d :=
  e.symm ▸ totalBound i d hd h


theorem boundAt (i d : Nat) (l : List Op) (e : l = operations (pools i))
    (hd : d = 2^i) (h : 1 ≤ d) (xs : List (List Op)) (he : xs = Dovetail.words l d) :
    xs.length ≤ allowance d := by
  rw [he, enumeration]
  exact forAlphabet l i d e hd h

theorem pageBound : pages.length ≤ allowance depth :=
  boundAt level depth alphabet alphabetDef depthDef (Nat.le_trans (by decide) many) pages pagesDef

theorem envelope {xs : List (List Op)} {d : Nat}
    (h : ∀ l ∈ xs, Known.{16,1} palette (request l) d) :
    ∃ k : Nat, Known.{16,1} palette k d ∧ (xs.map request).sum ≤ xs.length*k := by
  induction xs with
  | nil => exact ⟨0,l0_25.up (Nat.zero_le _),by simp⟩
  | cons a xs ih =>
    obtain ⟨k,hk,hs⟩ := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    rcases Nat.le_total (request a) k with le|le
    · refine ⟨k,hk,?_⟩
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
    · refine ⟨request a,h a List.mem_cons_self,?_⟩
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := Nat.le_trans hs (Nat.mul_le_mul_left xs.length le)
      omega

theorem requests (d : Nat) (l : List Op) (hl : l ∈ Dovetail.words alphabet d) :
    Known.{16,1} palette (request l) (128*d) := by
  obtain ⟨e,g⟩ := Dovetail.memWords.mp hl
  rw [← e]
  exact translate g


theorem certificate :
    ∃ k : Nat, Known.{16,1} palette k (128*depth) ∧ width ≤ 1+allowance depth*k := by
  have h : ∀ l ∈ pages, Known.{16,1} palette (request l) (128*depth) := by
    rw [pagesDef]
    exact requests depth
  obtain ⟨k,a,b⟩ := envelope (xs:=pages) h
  refine ⟨k, a, Nat.le_trans (Nat.le_of_eq widthDef) ?_⟩
  exact Nat.add_le_add_left (Nat.le_trans b (Nat.mul_le_mul_right k pageBound)) 1

end
end ReturnLaw.Transfer
