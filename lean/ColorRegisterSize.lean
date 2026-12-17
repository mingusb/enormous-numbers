import ColorLedger

namespace TreeColors
noncomputable section
namespace Register
open Vectors

def lowerRow (r : Row) := ∀ x, 0 < x → x ≤ r.start →
  2^(repeatOp (finish r.level) r.times x - x) * r.start ≤ r.out

theorem advanced (d k x : Nat) : x ≤ repeatOp (finish d) k x :=
  Nat.le_trans (Nat.le_add_right ..) (iterGE (further d) k x)

theorem more (d x) {j k : Nat} (p : j ≤ k) :
    repeatOp (finish d) j x ≤ repeatOp (finish d) k x := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (further d _))

theorem inspect {T : Table} {m} (a : sound T m) (i) (l : i < m) : lowerRow (T i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have e := a i l
    generalize g : T i = r at e ⊢
    obtain ⟨d,s,k,u⟩ := r
    intro x p q
    change x ≤ s at q
    change 2^(repeatOp (finish d) k x - x) * s ≤ u
    cases k with
    | zero =>
      rw [repeatOp,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
      exact e
    | succ k =>
      let b := repeatOp (finish d) k x
      have y : x ≤ b := advanced d k x
      cases d with
      | zero =>
        obtain ⟨j,r,v,h,t⟩ := e
        have f := ih j r (by omega)
        rw [h] at f
        have h' := f x p q
        change 2^(b-x) * s ≤ v at h'
        change 2^(b+1-x) * s ≤ u
        rw [show b+1-x=b-x+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
        omega
      | succ d =>
        obtain ⟨j,r,z,o,v,w,h,t,c⟩ := e
        have f := ih j r (by omega)
        have g' := ih z o (by omega)
        rw [h] at f
        rw [t] at g'
        have a' := f x p q
        change 2^(b-x) * s ≤ v at a'
        have hv : b ≤ v := by
          have w' := Nat.mul_le_mul_right s (Nat.lt_two_pow_self (n:=b-x))
          change (b-x+1)*s ≤ 2^(b-x) * s at w'
          have h0 : s+(b-x) ≤ (b-x+1)*s := by
            rw [Nat.succ_mul]
            have := Nat.le_mul_of_pos_right (b-x) (Nat.lt_of_lt_of_le p q)
            omega
          omega
        have f' := g' b (by omega) hv
        change 2^(repeatOp (finish d) (v+1) b - b) * v ≤ w at f'
        have z' := more d b (Nat.succ_le_succ hv)
        have z0 : b ≤ repeatOp (finish d) (b+1) b := advanced _ _ _
        change 2^(repeatOp (finish d) (b+1) b-x) * s ≤ u
        rw [show repeatOp (finish d) (b+1) b-x =
            (repeatOp (finish d) (b+1) b-b)+(b-x) by omega,Nat.pow_add,Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.sub_le_sub_right z' _)) a') (Nat.le_trans f' c)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < bits n := by
  obtain ⟨z,q⟩ := existsCode n
  have b := (minimumSpec (P:=fun k => ∃ y, y < 2^k ∧ certifies n y)
    ⟨z,z,Nat.lt_two_pow_self,q⟩).1
  obtain ⟨y,t,u,_,i,_,a,v,g⟩ := b
  have r := inspect a i (Nat.lt_succ_self _)
  rw [g] at r
  have p := r n (by omega) (Nat.le_refl _)
  change 2^(finish n n - n) * n ≤ v at p
  have w : v ≤ y := by
    rw [← show (decode y u i).out = v from congrArg Row.out g]
    exact Nat.mod_le _ _
  have j := Reactor.payoff h
  apply Nat.lt_of_not_ge
  intro no
  have b' := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_trans no (by omega : PlotScale.unit n ≤ finish n n - n))
  have e := Nat.le_mul_of_pos_right (2^(finish n n-n)) (show 0 < n by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans b' (Nat.le_trans e (Nat.le_trans p w))) t

end Register

theorem fiftyFifthLarge : 256 ≤ fiftyFifthEntry :=
  Nat.le_trans fiftyFourthLarge (Nat.le_of_lt fiftyFifthWins)

namespace PlotScale
theorem fiftySixthJump : unit fiftyFifthEntry < fiftySixthEntry :=
  Register.lower (Nat.le_trans (by decide) fiftyFifthLarge)
end PlotScale

theorem fiftySixthWins : fiftyFifthEntry < fiftySixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fiftyFifthLarge)) PlotScale.fiftySixthJump

end
end TreeColors
