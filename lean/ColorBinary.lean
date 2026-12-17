import ColorCoarsen

/-! Colour reduced binary matrices by their column words. A column
is a natural number with the first row in the least significant bit. -/
namespace TreeColors
noncomputable section
namespace Binary
open Ramsey

structure Basis (m L : Nat) where
  col : Rate
  pos : Rate
  bound : ∀ i, i < L → col i < 2^m
  fits : ∀ i, i < m → pos i < L
  pivot : ∀ i, i < m → col (pos i) = 2^i
  early : ∀ i, i < m → ∀ j, j < pos i → col j < 2^i

def applyBits (c : Rate) : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,x => if x < 2^m then applyBits c m x
    else c m ^^^ applyBits c m (x-2^m)

def image {k m L} (B : Basis k m) (A : Basis m L) :=
  chunk L (applyBits B.col m ∘ A.col)
def Found (n k N : Nat) (C : Paint) :=
  ∃ m L, ∃ A : Basis m L, L < N ∧ m = n + A.pos 0 + k ∧
    ∃ c, ∀ B : Basis k m, C (image B A) = c
def Counter (n k d N : Nat) :=
  ∃ C, (∀ w, C w < d) ∧ ¬Found n k N C
def run (n k d : Nat) := peak (Counter n k d)

end Binary

def thirtyFourthEntry := Binary.run thirtyThirdEntry thirtyThirdEntry thirtyThirdEntry

namespace Binary

theorem up : Increases (fun i => 2^i) :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide) h

theorem xorRise {r x : Nat} (b : x < 2^r) : 2^r ^^^ x = 2^r+x := by
  have g := Nat.two_pow_add_eq_or_of_lt b 1
  rw [Nat.mul_one] at g
  rw [g]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : r = i
  · subst i
    have h : x.testBit r = false := by rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt b];rfl
    simp [h]
  simp [e]

theorem zero (c m) : applyBits c m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [applyBits,ite_eq_left (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^m),ih]

theorem low {m r x} (c : Rate) (b : x < 2^r) (h : r ≤ m) :
    applyBits c m x = applyBits c r x := by
  induction h with
  | refl => rfl
  | @step j l ih =>
    rw [applyBits,ite_eq_left (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) l)),ih]

theorem single {m i} (c : Rate) (h : i < m) : applyBits c m (2^i) = c i := by
  rw [low (r:=i+1) c (up (Nat.lt_succ_self i)) h,applyBits,
    ite_eq_right (Nat.lt_irrefl _),Nat.sub_self,zero,Nat.xor_zero]

theorem small {m r} (c : Rate) (h : ∀ i, i < m → c i < 2^r) (x) (b : x < 2^m) :
    applyBits c m x < 2^r := by
  induction m generalizing x with
  | zero => exact Nat.pow_pos (by decide)
  | succ m ih =>
    rw [applyBits]
    specialize ih (fun i t => h i (by omega))
    rw [Nat.pow_succ] at b
    split
    · exact ih x ‹_›
    exact Nat.xor_lt_two_pow (h _ (Nat.lt_succ_self _)) (ih _ (by omega))

end Binary

end
end TreeColors
