import ColorTorsionPlay

namespace TreeColors
noncomputable section
namespace Dyadic

/-- The schedule belongs to one fixed binary expansion, common to all precisions. -/
def start : Nat → Nat
  | 0 => 0
  | r+1 => start r + Cells.ack (2*(r+4)) (r+4)

def phase (i : Nat) := peak (fun r => start r ≤ i)

def den : Nat → Nat
  | 0 => 16
  | i+1 => den i ^ (phase i + 3)

def stride (i : Nat) := den i ^ (phase i + 2)

def num : Nat → Nat
  | 0 => 1
  | i+1 => num i * stride i + 1

/-- At this depth the entire interval lies within distance q^(-n-1) of p/q. -/
def Inside (n p q i : Nat) :=
  p * den i * q^n < num i * q * q^n + den i ∧
  (num i+1) * q * q^n < p * den i * q^n + den i

def Good (n q : Nat) := 2 ≤ q ∧ ∃ p i, Inside n p q i

def least (n : Nat) := minimum (Good n)

end Dyadic

def thirtyEighthEntry := Dyadic.least thirtySeventhEntry

namespace Dyadic

theorem startGE (r) : r ≤ start r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r h =>
    rw [start]
    have := (Cells.ackFacts (2*(r+4))).2 (r+4)
    omega

theorem starts : Increases start := by
  apply increasesOfStep
  intro r
  rw [start]
  have := (Cells.ackFacts (2*(r+4))).2 (r+4)
  omega

theorem current (i : Nat) : Peak (fun r => start r ≤ i) (phase i) :=
  hasPeak (b:=i) (fun r h => Nat.le_trans (startGE r) h) ⟨0,Nat.zero_le _⟩

theorem split (i : Nat) : den (i+1) = den i * stride i := by
  rw [den, stride, Nat.pow_succ, Nat.mul_comm]

theorem growth (i : Nat) : i + 16 ≤ den i ∧ 4 * den i ≤ stride i := by
  have b (k) (u : k + 16 ≤ den k) : 4 * den k ≤ stride k := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0 < den k)
      (show 2 ≤ phase k + 2 by omega))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  suffices ∀ k, k+16 ≤ den k from ⟨this i,b i (this i)⟩
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [split]
    have t := b k ih
    have h := Nat.le_mul_of_pos_left (stride k) (by omega : 0 < den k)
    omega

theorem reduced (i : Nat) : Nat.Coprime (den i) (num i) := by
  cases i with
  | zero => change Nat.Coprime 16 1;decide
  | succ i =>
    have h : Nat.Coprime (stride i) (num (i+1)) := by
      rw [Nat.coprime_iff_gcd_eq_one,num,Nat.add_comm,Nat.gcd_add_mul_right_right,Nat.gcd_one_right]
    have e : den i ∣ stride i := by
      rw [stride,Nat.pow_succ]
      exact Nat.dvd_mul_left ..
    rw [den]
    exact (Nat.Coprime.coprime_dvd_left e h).pow_left _

end Dyadic

end
end TreeColors
