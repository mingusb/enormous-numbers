import ColorRatio

namespace TreeColors
noncomputable section
namespace Ratio

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

theorem divides {i k} (p : 0 < i) (q : i ≤ k) : i ∣ fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fact]
    by_cases e : i = k+1
    · subst i;exact Nat.dvd_mul_right ..
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left ..)

theorem factPos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- Any difference of two indices divides the common multiplier. -/
def reg (n i : Nat) := fact (slots n)*(i+1)+1

theorem big (n i) : 1 < reg n i :=
  Nat.succ_lt_succ (Nat.mul_pos (factPos _) (Nat.succ_pos _))

theorem relativelyPrime {n i j} (a : i < j) (b : j < slots n) :
    Nat.Coprime (reg n i) (reg n j) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.gcd_eq_one_iff.mpr
  intro c u v
  let m := fact (slots n)
  have d : c.Coprime m := by
    have t : Nat.Coprime (reg n i) m := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,reg,Nat.add_comm,Nat.mul_comm,
        Nat.gcd_add_mul_right_right,Nat.gcd_one_right]
    exact Nat.Coprime.coprime_dvd_left u t
  have e : reg n j = reg n i + m*(j-i) := by
    unfold m reg
    rw [Nat.add_right_comm,← Nat.mul_add,show i+1+(j-i) = j+1 by omega]
  rw [e] at v
  have l : c ∣ j-i := d.dvd_of_dvd_mul_left ((Nat.dvd_add_right u).mp v)
  exact d.eq_one_of_dvd (Nat.dvd_trans l (divides (by omega) (by omega)))

theorem apart {n i j} (a : i < slots n) (b : j < slots n) (e : i ≠ j) :
    Nat.Coprime (reg n i) (reg n j) := by
  rcases Nat.lt_or_gt_of_ne e with l|l
  · exact relativelyPrime l b
  exact (relativelyPrime l a).symm

def A (n) := reg n 0
def B (n) := reg n 1
def ticket (n i) := reg n (i+2)
def hot (n i) := reg n (n+3+i)
def aux (n i) := reg n (2*n+3+i)

def push (n i : Nat) : Fraction := (B n * ticket n i * aux n i,A n * hot n i)
def loop (n i : Nat) : Fraction := (hot n i,aux n i)
def quit (n i : Nat) : Fraction := (ticket n i,hot n i)
def back (n : Nat) : Fraction := (A n,B n)
def take (n : Nat) : Fraction := (A n,ticket n 0)
def wake (n i : Nat) : Fraction := (hot n i,ticket n (i+1))

def group (n : Nat) (f : Nat → Nat → Fraction) := (List.range n).map (f n)
def core (n : Nat) : Program := back n :: take n :: group n wake
def endPhase (n : Nat) : Program := group n quit ++ core n
def reset (n : Nat) : Program := group n loop ++ endPhase n
def engine (n : Nat) : Program := group n push ++ reset n

def input (n) := A n ^ n * ticket n n

end Ratio

end
end TreeColors
