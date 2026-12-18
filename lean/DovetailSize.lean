import DovetailDistinct
import DovetailDecoder

namespace Dovetail

theorem flats {α β : Type} {xs : List α} {g : α → List β} {n}
    (e : ∀ x, (g x).length = n) : (xs.flatMap g).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.flatMap_cons,List.length_append,e,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pairsLen {α β : Type} (x : List α) (y : List β) :
    (pairs x y).length = x.length*y.length :=
  flats (fun _ => List.length_map _)

theorem wordsLen {α : Type} (x : List α) (k : Nat) :
    (words x k).length = x.length^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [words,Nat.pow_succ,Nat.mul_comm]
    exact flats (fun _ => (List.length_map _).trans ih)

theorem actionCount (q : Nat) : (actions q).length = q*4+1 := by
  rw [actions,List.length_cons,flats (n:=4) (xs:=List.range q) (g:=fun t => (pairs bits bits).map fun p => Action.go p.1 p.2 t) (fun _ => (List.length_map _).trans rfl),
    List.length_range]

theorem tableCount (q : Nat) :
    (tables q).length = ((q*4+1)*(q*4+1))^q := by
  rw [tables,wordsLen,pairsLen,actionCount]

theorem batchCount (n) : (batch n).length = ((List.range (n+1)).map (jobs n)).sum := by
  rw [batch,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [flats (n:=2^(n-q)) (xs:=tables q)
    (g:=fun m => (words bits (n-q)).map fun w => Job.mk m w)
    (fun _ => (List.length_map _).trans (wordsLen bits (n-q))),
    tableCount]
  rfl

theorem widthBound (n) : 2^n ≤ (batch n).length := by
  have h : jobs n 0 = 2^n := by simp [jobs]
  have a := List.mem_map_of_mem (f:=jobs n)
    (List.mem_range.mpr (Nat.zero_lt_succ n))
  rw [batchCount,← h]
  generalize (List.range (n+1)).map (jobs n) = xs at *
  induction xs with
  | nil => cases a
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp a with e | e
    · rw [e]
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem roundSize (n) : (flags n).length = (roster n).length := by
  rw [observations,List.length_map]

theorem rosterBound (n) : 2^n ≤ (roster n).length+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [roster,List.length_append,Nat.pow_succ]
    have := widthBound n
    omega

theorem extent (t : Nat) : 2^t ≤ (trace (t+1)).length - 1 ∨ t = 0 := by
  cases t with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    rw [trace,List.length_append,roundSize]
    have := rosterBound (n+1+1)
    rw [Nat.pow_succ] at this
    have u : 1 ≤ 2^(n+1) := Nat.two_pow_pos _
    have v : n+1 < 2^(n+1) := Nat.lt_two_pow_self
    omega

theorem mammoth {t} (h : 0 < t) : 2^(2^t) ≤ output (t+1) :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) ((extent t).resolve_right (Nat.ne_of_gt h)))
    (bitLength t).1

end Dovetail
