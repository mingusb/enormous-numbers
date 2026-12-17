import ColorMassTail

namespace TreeColors
noncomputable section
namespace Pipeline
open Machine Lot PlotScale

theorem contributes {l : Tape} {f : Nat → Nat} {x} (u : x ∈ l)
    (b : 0 < f x) : 0 < sum l f := by
  induction l with
  | nil => cases u
  | cons a l ih =>
    rw [sumStep]
    rcases List.mem_cons.mp u with e|r
    · subst a;omega
    have := ih r;omega

theorem nonzero {w : Tape} {P} (a : ∀ i ∈ w, i < 16) (r : P w) :
    0 < mass digits w.length P := by
  induction w generalizing P with
  | nil =>
    change 0 < mass digits 0 P
    rw [mass,ite_eq_left r];exact Nat.zero_lt_one
  | cons i w ih =>
    rw [List.length_cons,mass]
    have h := List.forall_mem_cons.mp a
    exact contributes (x:=i) (List.mem_range.mpr h.1) (ih (P:=fun l => P (i::l)) h.2 r)

theorem charged {n v s} (p : Result s n v) (a : 4*(packet s).length < n^2) :
    v < quantile n := by
  apply Nat.lt_of_not_ge
  intro e
  have h : Tail n (quantile n) (packet s) := ⟨v,e,s,[],List.append_nil _,p⟩
  have b : ∀ i ∈ packet s, i < 16 := by
    intro i q
    rcases List.mem_append.mp q with m|m
    · exact Nat.lt_trans (tokens s i m) (by decide)
    rw [List.mem_singleton.mp m];decide
  have small := Nat.le_trans (Nat.le_mul_of_pos_right _ (nonzero b h))
    ((exactQuantile n).1 (packet s).length)
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) a
  rw [Nat.pow_mul] at large
  exact Nat.not_lt_of_le small large

def leap (x : Nat) := repeatOp unit (unit x) x
def pipeline (n : Nat) : Chain := List.replicate n (routine,main)

theorem sizePipeline (n : Nat) : (body (pipeline n)).length = 42*n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [show pipeline (i+1) = (routine,main) :: pipeline i from List.replicate_succ,
      body,List.length_cons,List.length_append,List.length_append,size,size,exactSize,ih]
    omega

theorem compute (k n : Nat) (h : 4 ≤ n) : Result (pipeline k) n (repeatOp leap k n) := by
  induction k generalizing n with
  | zero => exact .done
  | succ i ih =>
    rw [show pipeline (i+1) = (routine,main) :: pipeline i from List.replicate_succ,
      Vectors.turn]
    exact .step (demonstration h) (ih _ (iterBound h _))

theorem deep {n} (b : 256 ≤ n) : repeatOp leap n (best n) < quantile n := by
  obtain ⟨p,e,c,h⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have m := Machine.lower (by omega : 64 ≤ n)
  have g : 4 ≤ best n := Nat.le_trans (iterBound (by omega) _) (Nat.le_of_lt m)
  apply charged (.step h (compute n (best n) g))
  rw [packet,List.length_append,body,List.length_cons,List.length_append,List.length_append,
    size,size,sizePipeline,List.length_singleton]
  have y := Nat.mul_le_mul_right n b
  rw [Nat.pow_two]
  omega

theorem first {x} (a : 4 ≤ x) {i} (q : 0 < i) : leap x ≤ repeatOp leap i x := by
  induction q with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [repeatOp]
    have t := iterBound a (unit x)
    change 4 ≤ leap x at t
    have m := Nat.le_trans t ih
    exact Nat.le_trans ih (Nat.le_of_lt (steps m (Nat.lt_trans (by omega) (rise m))))

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (best n) n < quantile n := by
  have b : 4 ≤ n := by omega
  have y := Nat.lt_trans (steps b (Nat.lt_trans (by omega) (rise b)))
    (Machine.lower (by omega : 64 ≤ n))
  have p : 4 ≤ best n := by omega
  have e : repeatOp unit (best n) n ≤ leap (best n) :=
    Calculus.repeatBound (fun _ _ s m => monotone s m) (fun _ a => Nat.le_of_lt (rise a))
      b (Nat.le_of_lt y) (Nat.le_of_lt (rise p))
  exact Nat.lt_of_le_of_lt (Nat.le_trans e (first p (by omega : 0 < n))) (deep h)

end Pipeline

theorem thirtyFourthLarge : 256 ≤ thirtyFourthEntry :=
  Nat.le_trans thirtyThirdLarge (Nat.le_of_lt thirtyFourthWins)

namespace PlotScale
theorem thirtyFifthJump : repeatOp unit (Machine.best thirtyFourthEntry) thirtyFourthEntry < thirtyFifthEntry :=
  Pipeline.lower thirtyFourthLarge
end PlotScale

theorem thirtyFifthWins : thirtyFourthEntry < thirtyFifthEntry := by
  have a := thirtyFourthLarge
  have b := Machine.lower (Nat.le_trans (by decide : 64 ≤ 256) a)
  have s : 4 ≤ thirtyFourthEntry := Nat.le_trans (by decide) a
  have g : 4 ≤ Machine.best thirtyFourthEntry := Nat.le_trans (PlotScale.iterBound s _) (Nat.le_of_lt b)
  exact Nat.lt_trans (PlotScale.steps s (by omega : 0 < Machine.best thirtyFourthEntry))
    PlotScale.thirtyFifthJump

end
end TreeColors
