import ColorFreight

/-! Quantify the gain itself. Two independently chosen programs can
supply both the exponent and the positive quantity to compare against. -/
namespace TreeColors
noncomputable section
namespace Desk
open Cmd

def stretch (p q : Cmd) :=
  seq (seq (seq dup (call q)) (seq swap (seq (call p) inc)))
    (seq (loop (body (raise inc))) del)

theorem fitsStretch {n p q} (h : 256 ≤ n)
    (l : depth p + 5 ≤ n) (s : depth q + 5 ≤ n) :
    depth (stretch p q) ≤ n := by
  have k : depth (seq (loop (body (raise inc))) del) ≤ 32 := by decide
  simp only [stretch,depth] at *
  omega

theorem stretches {f n p q v b} (a : Solves f p n v) (r : Solves f q n b) :
    Solves f (stretch p q) n (b*2^(v+1)) := by
  let double := fun i : Nat => i*2
  have e (k) : repeatOp double k b = b*2^k := by
    induction k with
    | zero => simp [repeatOp]
    | succ k ih => rw [repeatOp,ih,Nat.pow_succ,← Nat.mul_assoc]
  rw [← e]
  exact .seq (.seq (.seq .dup (.call r)) (.seq .swap (.seq (.call a) .inc)))
    (.seq (cycling (g:=double) (timesTwo f) _ _) .del)

def Gain (f : Rate) (n b z : Nat) :=
  ∀ {p v}, depth p + 5 ≤ n → Solves f p n v →
    2^v < z - b ∧ 2^v < z / b

theorem Escapes.gain {g f} (e : Escapes g f) {n q b}
    (h : 256 ≤ n) (s : depth q + 5 ≤ n) (r : Solves f q n b)
    (w : 0 < b) : Gain f n b (g n) := by
  intro p v l a
  have t := e h (fitsStretch h l s) (stretches a r)
  have j : 2^v + 1 ≤ 2^(v+1) := by
    have d : 0 < 2^v := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  have y := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b j) t
  constructor
  · have d := Nat.le_mul_of_pos_left (2^v) w
    rw [Nat.mul_succ] at y
    omega
  apply (Nat.le_div_iff_mul_le w).mpr
  rw [Nat.mul_comm]
  exact Nat.le_of_lt y

theorem Escapes.record {g f} (e : Escapes g f) {n} (h : 256 ≤ n) :
    Gain f n n (g n) :=
  Escapes.gain e h (q:=seq dup del) (by change 2+5 ≤ n;omega)
    (.seq .dup .del) (by omega)

theorem Escapes.common {g f} (e : Escapes g f) {n} (h : 256 ≤ n)
    (w : 0 < f n) : Gain f n (f n) (g n) :=
  Escapes.gain e h (q:=ask) (by change 1+5 ≤ n;omega) .ask w

end Desk

end
end TreeColors
