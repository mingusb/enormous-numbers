import ColorPeriodic

namespace TreeColors
noncomputable section
namespace Wave

def signal (m d : Nat) := meter m (2^d+2^d) (square (2^d))
def drain (L r : Nat) :=
  4*energy (square L) (L+L) r - energy (square L) (L+L) (2*r)
theorem freq {L r} (p : 0 < L) (s : 2*r ≤ L) :
    3*drain L r = 16*(r:Int)^3 + 8*r := by
  have a := spectrum p (r:=r) (by omega)
  have b := spectrum p s
  rw [Int.natCast_mul, show ((↑(2:Nat)):Int) = 2 by rfl] at b
  unfold drain
  grind

theorem last {L} (p : 0 < L) : 3*drain L L = 8*(L:Int)^3 + 16*L := by
  have := spectrum p (Nat.le_refl L)
  rw [drain,gone p]
  grind

theorem dbl {i d : Nat} (p : i < d) :
    4*drain (2^d) (2^i) ≤ drain (2^d) (2^(i+1)) := by
  have a : 0 < 2^d := Nat.pow_pos (by decide)
  have b := freq (r:=2^i) a (by rw [Nat.mul_comm,← Nat.pow_succ];exact Nat.pow_le_pow_right (by decide) p)
  rcases Nat.lt_or_eq_of_le p with f|f
  · have c := freq (r:=2^(i+1)) a (by rw [Nat.mul_comm,← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) f)
    rw [Nat.pow_succ 2 i] at c ⊢
    rw [Int.natCast_mul,show ((↑(2:Nat)):Int) = 2 by rfl] at c
    have s : (1:Int) ≤ (↑(2^i:Nat):Int) := by have := Nat.lt_two_pow_self (n:=i);omega
    have z := Int.mul_nonneg (by omega : (0:Int) ≤ (↑(2^i:Nat):Int) - 1)
      (Int.mul_nonneg (by omega : (0:Int) ≤ (↑(2^i:Nat):Int))
        (by omega : (0:Int) ≤ (↑(2^i:Nat):Int)+1))
    grind
  subst d
  have c := last a
  rw [Nat.pow_succ 2 i] at c b ⊢
  rw [Int.natCast_mul,show ((↑(2:Nat)):Int) = 2 by rfl] at c
  grind

variable {d m i : Nat}
theorem tick (h : i ≤ m) : loss (signal m d) i = 4^(m-i)*drain (2^d) (2^i) := by
  unfold loss signal meter
  simp only [show m+1-i = m-i+1 by omega, show m+1-(i+1) = m-i by omega,
    Nat.pow_succ 2 i,Nat.mul_comm (2^i) 2,Int.pow_succ,drain]
  grind

theorem rising (h : d ≤ m) (l : i < d) :
    loss (signal m d) i ≤ loss (signal m d) (i+1) := by
  rw [tick (by omega),tick (by omega),show m-i = m-(i+1)+1 by omega,Int.pow_succ,Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left (dbl l) (Int.pow_nonneg (by decide))

theorem positive (h : d ≤ m) : 0 < loss (signal m d) d := by
  rw [tick h]
  apply Int.mul_pos (Int.pow_pos (by decide))
  have p := Nat.lt_two_pow_self (n:=d)
  have z := last (by omega : 0 < 2^d)
  have q : 0 < (↑(2^d:Nat):Int)^3 := Int.pow_pos (by omega)
  omega

theorem dead (m) (h : d < i) : signal m d i = 0 := by simp [signal,meter,squareOff h]
theorem allowed (m d) : mix m (signal m d) :=
  .one (by have := Nat.lt_two_pow_self (n:=d);omega) (period _)

end Wave

end
end TreeColors
