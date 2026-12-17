import ColorReceipts

namespace TreeColors
open Classical
noncomputable section
namespace Receipts
open Query Suite

theorem split {m B} (u : safe (m+1) B) :
    mass (m+1) (weight B) ≤ mass m (weight (left B)) + mass m (weight (right B)) := by
  rw [mass,← plus,← plus,← plus]
  apply monotone
  intro x y h
  have d : ¬(B.1 (front true x) ∧ B.2 (front true y)) :=
    fun p => u _ _ p (by rw [prepend,h];rfl)
  simp only [cut,weight,accepts,left,right,either,Function.comp_apply]
  grind

theorem capacity {m B} (h : safe m B) : mass m (weight B) ≤ 2^m := by
  induction m generalizing B with
  | zero => simp [mass,weight];split <;> decide
  | succ m ih =>
    have t := both h
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans (split h) (Nat.add_le_add (ih t.1) (ih t.2))

def many : Family → Count
  | [] => fun _ _ => 0
  | b::l => fun x y => weight b x y + many l x y

theorem included {B L x y} (h : B ∈ L) (a : accepts B x y) : 1 ≤ many L x y := by
  induction L with
  | nil => contradiction
  | cons b l ih =>
    rw [many]
    rcases List.mem_cons.mp h with rfl|p
    · simp [weight,a]
    exact Nat.le_trans (ih p) (Nat.le_add_left ..)

theorem cap {m} {l : Family} (h : ∀ B ∈ l, safe m B) :
    mass m (many l) ≤ l.length * 2^m := by
  induction l with
  | nil => simp [many,constant]
  | cons B l ih =>
    obtain ⟨g,u⟩ := List.forall_mem_cons.mp h
    rw [show many (B::l) = fun x y => weight B x y + many l x y from rfl,
      plus,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih u) (capacity g)

theorem ratio (m) : 3^m ≤ cost m * 2^m := by
  obtain ⟨l,⟨h,t⟩,e⟩ := (optimum m).1
  have v : mass m (fun _ _ => 1) ≤ mass m (many l) := by
    apply monotone
    intro x y g
    obtain ⟨B,u,a⟩ := t x y g
    exact included u a
  rw [constant,Nat.mul_one] at v
  rw [← e]
  exact Nat.le_trans v (cap h)

theorem scaled (m) : 2^(m/2) * 2^m ≤ 3^m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      rw [show (k+2)/2 = k/2+1 by omega, Nat.pow_succ, Nat.pow_add, Nat.pow_add 3]
      have v := Nat.mul_le_mul (ih k (by omega)) (by decide : 2 * 2^2 ≤ 3^2)
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) v

theorem manyNeeded (m) : 2^(m/2) ≤ cost m :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (scaled m) (ratio m)) (Nat.pow_pos (by decide))

theorem linear (m) : m * 2^m < 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      have a : (k+2+1)*2 ≤ (k+2)*3 := by omega
      rw [Nat.pow_succ,Nat.pow_succ 3]
      have t := Nat.mul_le_mul_right (2^(k+2)) a
      have v := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 3)
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) t)
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) v)

theorem bill (m) : m < cost m :=
  Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (linear m) (ratio m))

end Receipts

theorem fortyFourthLarge : 256 ≤ fortyFourthEntry :=
  Nat.le_trans fortyThirdLarge (Nat.le_of_lt fortyFourthWins)

namespace PlotScale
theorem fortyFifthJump : unit fortyFourthEntry < fortyFifthEntry :=
  Nat.lt_trans (Reactor.lower (Nat.le_trans (by decide : 4 ≤ 256) fortyFourthLarge))
    (Receipts.bill _)
end PlotScale

theorem fortyFifthWins : fortyFourthEntry < fortyFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyFourthLarge)) PlotScale.fortyFifthJump

end
end TreeColors
