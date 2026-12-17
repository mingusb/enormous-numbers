import ParityRank

/-! The last occupied coefficient determines the whole shift span.
Use shifts for all shorter rows, then cancel the final bit by XOR. -/

namespace Parity
open Classical
noncomputable section

def bound (B : Space) (n : Nat) := ∀ x, B x → (∃ m, short m x) → short n x

def width (B : Space) :=
  if h : ∃ n, bound B n ∧ ∀ m, bound B m → n ≤ m then choose h else 0

variable {B : Space} {x : Row} {n : Nat}

theorem short.up (a : short n x) {m} (e : n ≤ m) : short m x :=
  fun _ b => a _ (Nat.le_trans e b)

theorem short.close (a : short (n+1) x) (p : x n = false) : short n x := by
  intro i w
  rcases Nat.eq_or_lt_of_le w with rfl|b
  · exact p
  exact a i b

theorem boundedSpan (h : bound B n) (a : span B x) : short n x := by
  induction a with
  | silent => exact fun _ _ => rfl
  | take g p => exact h _ g p
  | mix _ _ y z => exact fun i w => by rw [plus,y i w,z i w];rfl
  | down _ z => exact fun i w => z _ (Nat.le_succ_of_le w)

theorem span.nil (h : short 0 x) : span B x :=
  (show x = zero from funext fun i => h i (Nat.zero_le _)).symm ▸ span.silent

theorem extendSpan (a : span B x) (m : short (n+1) x) (c : x n = true)
    (h : ∀ y, short n y → span B y) : ∀ y, short (n+1) y → span B y := by
  intro y t
  cases d : y n with
  | false => exact h y (t.close d)
  | true =>
    have r : short (n+1) (plus y x) := fun i b => by rw [plus,t i b,m i b];rfl
    have z := h _ (r.close (by rw [plus,d,c];rfl))
    have u : plus (plus y x) x = y := by
      funext i
      simp [plus]
    rw [← u]
    exact z.mix a

theorem complete (a : span B x) (m : short (n+1) x) (c : x n = true) :
    ∀ y, short (n+1) y → span B y := by
  induction n generalizing x with
  | zero => exact extendSpan a m c (fun _ h => span.nil h)
  | succ n ih =>
    exact extendSpan a m c (ih a.down (fun _ h => m _ (Nat.succ_le_succ h)) c)

theorem attained (h : ∃ n, bound B n) : bound B (width B) ∧ ∀ m, bound B m → width B ≤ m := by
  obtain ⟨n,b⟩ := h
  have w : ∃ n, bound B n ∧ ∀ m, bound B m → n ≤ m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases z : ∃ m, m < n ∧ bound B m
      · obtain ⟨m,u,k⟩ := z
        exact ih _ u k
      exact ⟨n,b,fun m c => Nat.le_of_not_lt fun d => z ⟨m,d,c⟩⟩
  rw [width,dite_eq_left w]
  exact choose_spec w

theorem lastBit (a : bound B (n+1)) (h : ¬bound B n) :
    ∃ x, B x ∧ short (n+1) x ∧ x n = true := by
  apply Classical.byContradiction
  intro no
  apply h
  intro x p t
  have b := a x p t
  apply b.close
  cases e : x n with
  | false => rfl
  | true => exact (no ⟨x,p,b,e⟩).elim

theorem shiftSpace (h : ∃ n, bound B n) : span B = short (width B) := by
  obtain ⟨a,u⟩ := attained h
  funext x
  refine propext ⟨boundedSpan a,?_⟩
  generalize width B = n at *
  cases n with
  | zero => exact span.nil
  | succ m =>
    obtain ⟨z,w,v,d⟩ := lastBit a (fun t => Nat.not_succ_le_self _ (u m t))
    exact complete (.take w ⟨_,v⟩) v d x

theorem exactRank (h : ∃ n, bound B n) : rank (span B) = 2^width B := by
  rw [shiftSpace h,dimension]

end
end Parity
