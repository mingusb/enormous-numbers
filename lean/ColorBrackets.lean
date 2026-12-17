import ColorGambler

namespace TreeColors
noncomputable section
namespace Capital

def shift (w : Account) (j : Nat) : Account := fun h => w h+j

theorem richer {m w} (e : fair m w) (j) : fair (m+j) (shift w j) := by
  refine ⟨congrArg (·+j) e.1,fun h => ?_⟩
  have g := e.2 h
  unfold shift
  omega

theorem unchanged (w j k) : noisy (shift w j) k = noisy w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [noisy,noisy,ih]
    funext h
    simp [shift]

theorem monotone (d) {n m} (l : n ≤ m) : delay d n ≤ delay d m := by
  cases d with
  | zero => exact Nat.succ_le_succ l
  | succ d =>
    rw [delay]
    apply (minimumSpec (P:=enough (delay d) n) ⟨_,certain _ _⟩).2
    intro w e
    have v := (minimumSpec (P:=enough (delay d) m) ⟨_,certain _ _⟩).1
    have r := richer e (m-n)
    rw [show n+1+(m-n)=m+1 by omega] at r
    obtain ⟨t,h,s,p⟩ := v _ r
    rw [good,unchanged] at p
    exact ⟨t,Nat.le_trans l h,s,p⟩

def rounds (d n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (repeatOp (delay d) (k+1) n-1)::rounds d n k

theorem lengthRounds (d n k) : (rounds d n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rounds,List.length_cons,ih]

theorem overlap (d n t k) (p : t < repeatOp (delay d) k n) (q : n ≤ t) :
    ∃ i ∈ rounds d n k, t ≤ i ∧ i < delay d t := by
  induction k with
  | zero => exact False.elim (Nat.not_le_of_lt p q)
  | succ k ih =>
    rw [rounds]
    by_cases h : t < repeatOp (delay d) k n
    · obtain ⟨i,e,b⟩ := ih h
      exact ⟨i,List.mem_cons_of_mem _ e,b⟩
    have u : repeatOp (delay d) (k+1) n ≤ delay d t :=
      monotone d (Nat.le_of_not_gt h)
    exact ⟨_,List.mem_cons_self,by omega,by omega⟩

theorem attained (d n) : enough (delay d) n (delay (d+1) n) := by
  rw [delay]
  exact (minimumSpec (P:=enough (delay d) n) ⟨_,certain _ _⟩).1

theorem starts (d n) : n ≤ delay d n := by
  cases d with
  | zero => exact Nat.le_succ n
  | succ d =>
    obtain ⟨_,u,b,_⟩ := attained d n _ (play [] (n+1))
    exact Nat.le_trans u b

theorem upper (d n) :
    delay (d+1) n ≤ repeatOp (delay d) (2*(n+1)*(n+1)+1) n := by
  have eq : next (delay d) = delay d := by
    funext i
    have h := starts d i
    unfold next
    omega
  have c := certain (delay d) n
  rw [eq] at c
  rw [delay]
  exact (minimumSpec (P:=enough (delay d) n) ⟨_,c⟩).2 _ c

theorem bracket (d n) :
    let m := n+1
    repeatOp (delay d) (m*m/2+1) n ≤ delay (d+1) n ∧
    delay (d+1) n ≤ repeatOp (delay d) (2*m*m+1) n := by
  refine ⟨?_,upper d n⟩
  let l := rounds d n ((n+1)*(n+1)/2+1)
  obtain ⟨t,u,b,e⟩ := attained d n _ (play l (n+1))
  apply Nat.le_trans _ b
  apply Nat.le_of_not_gt
  intro early
  obtain ⟨i,r,f,q⟩ := overlap d n t _ early u
  have c := reserve r f
  rw [lengthRounds] at c
  exact secured l _ _ _ i r f (by omega) (by omega) (by unfold l;omega) e

theorem forced (d n) (h : 2 ≤ n) : Vectors.finish d n ≤ delay d n := by
  induction d generalizing n with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have g (j) : repeatOp (Vectors.finish d) j n ≤ repeatOp (delay d) j n := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j p =>
        have e := Vectors.iterGE (Vectors.further d) j n
        exact Nat.le_trans (ih _ (by omega)) (monotone _ p)
    have b : n+1 ≤ (n+1)*(n+1)/2+1 := by
      have u := Nat.mul_le_mul_right (n+1) (by omega : 2 ≤ n+1)
      omega
    rw [Vectors.finish]
    apply Nat.le_trans (g _)
    apply Nat.le_trans _ (bracket d n).1
    generalize (n+1)*(n+1)/2+1=k at *
    induction b with
    | refl => exact Nat.le_refl _
    | step _ p => exact Nat.le_trans p (starts d _)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < delay n n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right ..) (Reactor.payoff h))
    (forced n n (by omega))

end Capital

theorem fortyEighthLarge : 256 ≤ fortyEighthEntry :=
  Nat.le_trans fortySeventhLarge (Nat.le_of_lt fortyEighthWins)

namespace PlotScale
theorem fortyNinthJump : unit fortyEighthEntry < fortyNinthEntry :=
  Capital.lower (Nat.le_trans (by decide) fortyEighthLarge)
end PlotScale

theorem fortyNinthWins : fortyEighthEntry < fortyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyEighthLarge)) PlotScale.fortyNinthJump

end
end TreeColors
