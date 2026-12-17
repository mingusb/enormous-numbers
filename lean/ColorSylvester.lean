import ColorUnitSum

namespace TreeColors
noncomputable section
namespace Reciprocals

def cash : Rate
  | 0 => 1
  | j+1 => cash j*(cash j+1)
def den (i) := cash i+1
def share (k i) := cash k/den i

theorem grows (k) : k < cash k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cash]
    have := Nat.le_mul_of_pos_left (cash k+1) (show 0 < cash k by omega)
    omega

theorem up (i j : Nat) (h : i ≤ j) : cash i ≤ cash j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [cash]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (by omega))

theorem bills {i k} (h : i < k) : den i * share k i = cash k := by
  apply Nat.mul_div_cancel'
  induction h with
  | refl => exact Nat.dvd_mul_left ..
  | step _ ih => rw [cash]; exact Nat.dvd_mul_right_of_dvd ih _

theorem priceTag (k) : prod den k = cash k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod,ih];rfl

theorem account {i k} (h : i ≤ k) :
    cash i*total (share k) i + cash k = cash i*cash k := by
  induction i with
  | zero => simp [cash,total]
  | succ i ih =>
    specialize ih (by omega)
    have a := bills h
    change (cash i+1) * share k i = _ at a
    have b := congrArg (fun t => (cash i+1)*t) ih
    rw [cash,total,Nat.mul_add,Nat.mul_assoc (cash i) (cash i+1) (share k i),a]
    grind

theorem witness (k) : total (share k) k + 1 = cash k := by
  have h := grows k
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < cash k)
  rw [Nat.mul_add,Nat.mul_one]
  exact account (Nat.le_refl k)

theorem legal (k) : fits k (cash k) den (share k) := by
  have g := grows k
  have h := witness k
  exact ⟨by omega,fun i p => bills p,fun i j l _ => Nat.succ_le_succ (up i j l),by omega⟩

theorem attained (k) : close k (cash k) := by
  refine ⟨_,_,_,legal k,?_⟩
  rw [show cash k-total (share k) k = 1 by have := witness k;omega,Nat.mul_one]
  exact Nat.le_refl _

theorem ratios {i D Q u v : Nat} (p : 0 < i) (h : 0 < D) (e : i*v+D=i*D) :
    Q+i*u ≤ i*Q ↔ u*D ≤ v*Q := by
  have a := congrArg (fun t => t*Q) e
  change (i*v+D)*Q = (i*D)*Q at a
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_right_comm, Nat.mul_comm D Q] at a
  conv => lhs; rw [← Nat.mul_le_mul_right_iff h,Nat.add_mul,Nat.mul_assoc]
  conv => rhs; rw [← Nat.mul_le_mul_left_iff p]
  omega

theorem subtotal (f : Rate) {j k} (l : j ≤ k) : total f j ≤ total f k := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem shorter {k Q x X i} (h : fits k Q x X) (l : i ≤ k) : fits i Q x X :=
  ⟨h.1,fun j e => h.2.1 j (by omega),fun a b g p => h.2.2.1 a b g (by omega),
    Nat.lt_of_le_of_lt (subtotal _ l) h.2.2.2⟩

theorem curtiss {k Q x X} (h : fits k Q x X) : Q ≤ cash k*(Q-total X k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have u := grows k
    have b (i) (e : i ≤ k) :=
      ratios (u:=total X i) (Q:=Q) (Nat.lt_of_le_of_lt (Nat.zero_le _) (grows i))
        (show 0 < cash k by omega) (account e)
    have f (i) (l : i < k) :
        total X i*cash k ≤ total (share k) i * Q := by
      have p := ih i l (shorter h (Nat.le_of_lt l))
      rw [Nat.mul_sub] at p
      have := h.1
      exact (b i (by omega)).mp (by omega)
    by_cases e : total X k*cash k ≤ total (share k) k*Q
    · have := (b _ (Nat.le_refl k)).mpr e
      rw [Nat.mul_sub]
      omega
    have c := exchange h (legal k) f (Nat.le_of_not_ge e)
    rw [priceTag] at c
    exact Nat.le_trans (gap h) (Nat.mul_le_mul_right _ c)

theorem sharp (k) : best k = cash k := by
  have q : ∀ m, close k m → m ≤ cash k := by
    rintro m ⟨Q,x,X,h,e⟩
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans e (curtiss h))
      (Nat.sub_pos_of_lt h.2.2.2)
  have p : Peak (close k) (best k) := hasPeak q ⟨_,attained k⟩
  exact Nat.le_antisymm (q _ p.1) (p.2 _ (attained k))

theorem large (k) : k < best k := by rw [sharp]; exact grows k
end Reciprocals

theorem sixtySeventhLarge : 256 ≤ sixtySeventhEntry :=
  Nat.le_trans sixtySixthLarge (Nat.le_of_lt sixtySeventhWins)

namespace PlotScale
theorem sixtyEighthJump :
    repeatOp unit (Signals.depth sixtySeventhEntry) sixtySeventhEntry < sixtyEighthEntry :=
  Nat.lt_trans (Signals.lower sixtySeventhLarge) (Reciprocals.large _)
end PlotScale

theorem sixtyEighthWins : sixtySeventhEntry < sixtyEighthEntry := by
  have h := sixtySeventhLarge
  have b : sixtySeventhEntry ≤ Signals.depth sixtySeventhEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtySeventhEntry))
    PlotScale.sixtyEighthJump

end
end TreeColors
