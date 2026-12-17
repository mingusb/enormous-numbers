import ColorMosaic

namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell

def mass (Y : Boards) (l : Int) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass Y l j k + bit (Y (l+k) j).2

variable {n w h : Nat} {R : Rule} {s : Tape} {l : Int} {X : Rails} {Y : Boards}

theorem row (p : Fits n (tiles n R) s w h l X Y) (j : Nat) (a : j < h)
    (k : Nat) (u : k ≤ w) :
    mass Y l j k = bit (X (l+k) j).2.2 + 2 * mass Y l (j+1) k := by
  induction k with
  | zero => simp [mass,(p.ends _ a).1,rim,bit]
  | succ k ih =>
    have q : bit (X (l+k) j).2.2 + bit (Y (l+k) j).2 =
        bit (X (l+k+1) j).2.2 + 2 * bit (Y (l+k) (j+1)).2 :=
      (forced (p.use (l+k) j (by omega) (by omega) a)).2.2.2
    rw [mass,mass,show l+(↑(k+1 : Nat) : Int) = l+k+1 by omega]
    have := ih (by omega)
    omega

theorem period (p : Fits n (tiles n R) s w h l X Y) :
    w = 2^h * mass Y l h w := by
  have start (k : Nat) (u : k ≤ w) : mass Y l 0 k = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [mass,p.foot (l+k) (by omega) (by omega),ih (by omega)]
      rfl
  suffices ∀ j, j ≤ h → w = 2^j * mass Y l j w from this _ (Nat.le_refl _)
  intro j a
  induction j with
  | zero => simp [start _ (Nat.le_refl w)]
  | succ j ih =>
    have b := row p j a w (Nat.le_refl _)
    rw [(p.ends _ a).2,show bit rim.2.2 = 0 from rfl,Nat.zero_add] at b
    exact (ih (by omega)).trans (by rw [b,Nat.pow_succ,Nat.mul_assoc])

theorem wide (p : Fits n (tiles n R) s w h l X Y) : 2^h ≤ w := by
  have a := period p
  have q := p.right
  have v := p.left
  have b : 0 < mass Y l h w := by
    by_cases t : mass Y l h w = 0
    · rw [t,Nat.mul_zero] at a;omega
    omega
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ b) (Nat.le_of_eq a.symm)

def quotient (m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => quotient m j / 2
def digit (m j : Nat) := decide (quotient m j % 2 = 1)
def carry (m j : Nat) := decide (quotient m j < quotient (m+1) j)

theorem column (m j : Nat) :
    bit (digit m j) + bit (carry m j) = bit (digit (m+1) j) + 2 * bit (carry m (j+1)) := by
  have close (t : Nat) :
      quotient m t ≤ quotient (m+1) t ∧ quotient (m+1) t ≤ quotient m t + 1 := by
    induction t with
    | zero => simp [quotient]
    | succ t ih => simp only [quotient];omega
  have := close j
  simp [bit,digit,carry,quotient]
  grind

theorem cycleEnd (b h j : Nat) (t : j < h) : digit (b*2^h) j = false := by
  have a : quotient (b*2^h) j = b*2^(h-j) := by
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [quotient,ih (by omega),show h-i = (h-(i+1))+1 by omega,Nat.pow_succ,
          ← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  unfold digit
  rw [a,show h-j = (h-j-1)+1 by omega,Nat.pow_succ,← Nat.mul_assoc]
  simp

theorem firstDigit (j) : digit 0 j = false := by
  have a : quotient 0 j = 0 := by
    induction j with
    | zero => rfl
    | succ i ih => simp [quotient,ih]
  simp [digit,a]

end Mosaic

end
end TreeColors
