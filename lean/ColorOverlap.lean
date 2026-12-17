import ColorPeriod

namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell Rewrite

def readRow (Y : Boards) (l : Int) (w j : Nat) : Tape := fun i =>
  if l ≤ i ∧ i < l+w then (Y i j).1 else blank

variable {n w h : Nat} {R : Rule} {s : Tape} {l : Int} {X : Rails} {Y : Boards}

theorem overlaps (p : Fits n (tiles n R) s w h l X Y)
    {j} (a : j < h) {i : Int} (u : l ≤ i) (v : i ≤ l+w) :
    (X i j).1 = readRow Y l w j (i-1) ∧ (X i j).2.1 = readRow Y l w j i := by
  constructor
  · by_cases e : i = l
    · subst i
      rw [(p.ends j a).1,readRow,ite_eq_right (by omega)];rfl
    have t := forced (p.use (i-1) j (by omega) (by omega) a)
    have d : (X (i-1+1) j).1 = (Y (i-1) j).1 := t.1.symm.trans t.2.1
    rw [show i-1+1 = i by omega] at d
    exact d.trans (ite_eq_left (by omega)).symm
  by_cases e : i = l+w
  · subst i
    rw [(p.ends j a).2,readRow,ite_eq_right (by omega)];rfl
  have d : (X i j).2.1 = (Y i j).1 := (forced (p.use i j u (by omega) a)).2.1
  exact d.trans (ite_eq_left (by omega)).symm

theorem decoded (p : Fits n (tiles n R) s w h l X Y) (zero : R (blank,blank,blank) = blank)
    {j} (a : j < h) : tick R (readRow Y l w j) = readRow Y l w (j+1) := by
  funext i
  unfold tick
  by_cases box : l ≤ i ∧ i < l+w
  · have u := overlaps p a box.1 (Int.le_of_lt box.2)
    have v := overlaps p a (i:=i+1) (by omega) (by omega)
    rw [← u.1,← u.2,← v.2,readRow,ite_eq_left box]
    exact (forced (p.use _ _ box.1 box.2 a)).2.2.1
  have b (k : Int) (e : k ≤ l ∨ l+w ≤ k+1) : readRow Y l w j k = blank := by
    have z : l < l+w := Int.lt_of_le_of_lt p.left (by have := p.right;omega)
    by_cases q : l ≤ k ∧ k < l+w
    · rcases (show l = k ∨ k = l+w-1 by omega) with a₀|a₀
      · rw [← a₀,← (overlaps p a (i:=l) (by omega) (by omega)).2,(p.ends j a).1];rfl
      rw [a₀,← (overlaps p a (i:=l+w) (by omega) (by omega)).1,(p.ends j a).2];rfl
    exact ite_eq_right q
  rw [b (i-1) (by omega),b i (by omega),b (i+1) (by omega),zero]
  exact (ite_eq_right box).symm

theorem replay (p : Fits n (tiles n R) s w h l X Y) (b : Budget n R s) :
    repeatOp (tick R) h s = dead := by
  have start : s = readRow Y l w 0 := by
    funext i
    by_cases e : l ≤ i ∧ i < l+w
    · rw [readRow,ite_eq_left e,p.foot i e.1 e.2]
    rw [readRow,ite_eq_right e]
    apply (b.2.2 i).2
    intro q
    have a := p.left
    have t := p.right
    rcases List.mem_cons.mp q with rfl|m
    · omega
    obtain ⟨k,u,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp u
    change ¬(l ≤ (k:Int) ∧ (k:Int) < l+w) at e
    omega
  have line (j) (a : j ≤ h) : repeatOp (tick R) j s = readRow Y l w j := by
    induction j with
    | zero => exact start
    | succ j ih => exact (congrArg (tick R) (ih (by omega))).trans (decoded p b.1 a)
  rw [line _ (Nat.le_refl _)]
  funext i
  unfold readRow
  split
  · exact p.roof i (by omega) (by omega)
  rfl

theorem follows {k t} (e : Path (Move R) k s t) : repeatOp (tick R) k s = t := by
  induction e with
  | stay => rfl
  | via a _ ih =>
    rw [show _ + 1 = 1 + _ from Nat.add_comm _ 1,repeatAdd]
    exact (congrArg (repeatOp (tick R) _) a.2).trans ih

theorem wait {k} (e : Path (Move R) k s dead)
    (a : repeatOp (tick R) h s = dead) : k ≤ h := by
  induction k generalizing s h with
  | zero => omega
  | succ k ih =>
    cases e with
    | via m q =>
      cases h with
      | zero => exact False.elim (m.1 a)
      | succ h =>
        rw [Nat.add_comm h 1,repeatAdd] at a
        exact Nat.succ_le_succ (ih q ((congrArg (repeatOp (tick R) h) m.2).symm.trans a))

end Mosaic

end
end TreeColors
