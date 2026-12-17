import ColorSweep

namespace TreeColors
noncomputable section
namespace Cells
open Cell Rewrite

def ack : Nat → Rate
  | 0 => fun b => b+1
  | k+1 => fun b => repeatOp (ack k) (b+1) 1

theorem returns {n k} (u : k ≤ 2*n) (b p) (s : List Nat) (h : Within n s) :
    ∃ j, Path (Move (rule n)) j (board p k s b) (resume (p-1) s (ack k b)) := by
  induction k generalizing b p s with
  | zero => exact ⟨1,.via (zeroStep h _ _) .stay⟩
  | succ k ih =>
    induction b generalizing p s with
    | zero =>
      obtain ⟨j,e⟩ := ih (by omega) 1 p s h
      exact ⟨j+1,.via (spawn u h _) e⟩
    | succ b v =>
      obtain ⟨j,e⟩ := v (p+1) (k::s) (List.forall_mem_cons.mpr ⟨by omega,h⟩)
      rw [show p+1-1 = p by omega] at e
      obtain ⟨m,w⟩ := ih (by omega) (ack (k+1) b) p s h
      exact ⟨j+m+1,.via (split u h p b) (chain e w)⟩

theorem noMore (b i : Nat) (h : b ≤ i) : marks b i = blank := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    cases i with
    | zero => omega
    | succ i => exact ih i (by omega)

def start (n) := board 0 (2*n) [] n

theorem budget (n) : Budget n (rule n) (start n) := by
  refine ⟨(ruleOK n).1,(ruleOK n).2,?_⟩
  have h : Within n [] := by simp [Within]
  intro z
  refine ⟨fun _ => good 0 (safeL h) (headFits (Nat.le_refl _)) (safeR n n) z,?_⟩
  intro m
  have a : z < -1 ∨ (n : Int) < z := by
    apply Classical.byContradiction
    intro e
    apply m
    by_cases b : z = -1
    · subst z; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨z.toNat,List.mem_range.mpr (by omega),by change (z.toNat : Int) = z;omega⟩)
  rcases a with p|p
  · rw [start,board,show z = left 0 ((-2-z).toNat+1) by unfold left;omega,atLeft]
    rfl
  rw [start,board,show z = right 0 (z-1).toNat by unfold right;omega,atRight]
  exact noMore _ _ (by omega)

theorem duration (n : Nat) : ack (2*n) n < run n := by
  obtain ⟨j,e⟩ := returns (Nat.le_refl (2*n)) n 0 [] (by simp [Within])
  have u := chain e (erase n (0-1) (ack (2*n) n))
  have h := (attained n).2 _ ⟨_,_,budget n,u⟩
  omega

theorem ackFacts (k : Nat) : Increases (ack k) ∧ ∀ x, x < ack k x := by
  induction k with
  | zero => exact ⟨fun _ _ l => Nat.succ_lt_succ l,fun _ => Nat.lt_succ_self _⟩
  | succ k ih =>
    refine ⟨increasesOfStep (fun _ => ih.2 _),fun x => ?_⟩
    have h := Vectors.iterGE ih.2 (x+1) 1
    exact Nat.lt_of_lt_of_le (by omega) h

theorem extra (k x) : x+2 ≤ ack (k+1) x := by
  have t := Vectors.iterGE (ackFacts k).2 (x+1) 1
  exact Nat.le_trans (by omega) t

theorem paid (k x : Nat) : repeatOp (ack k) (x+1) x ≤ ack (k+2) x := by
  let a := repeatOp (ack (k+1)) x 1
  have l (i) : 1+2*i ≤ repeatOp (ack (k+1)) i 1 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [repeatOp]
      exact Nat.le_trans (by omega) (extra k _)
  have p : 1+2*x ≤ a := l x
  have b : x ≤ repeatOp (ack k) (a-x) 1 :=
    Nat.le_trans (by omega) (Vectors.iterGE (ackFacts k).2 _ _)
  change _ ≤ repeatOp (ack k) (a+1) 1
  rw [show a+1 = (a-x)+(x+1) by omega, repeatAdd _ (a-x) (x+1) 1]
  suffices ∀ i, repeatOp (ack k) i x ≤ repeatOp (ack k) i (repeatOp (ack k) (a-x) 1) from
    this (x+1)
  intro i
  induction i with
  | zero => exact b
  | succ i ih => exact Ramsey.weak (ackFacts k).1 ih

theorem fast (k x : Nat) : Vectors.finish k x ≤ ack (2*k) x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.mul_succ,Vectors.finish]
    apply Nat.le_trans _ (paid _ _)
    suffices ∀ i, repeatOp (Vectors.finish k) i x ≤ repeatOp (ack (2*k)) i x from
      this (x+1)
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i hp =>
      exact Nat.le_trans (ih _) (Ramsey.weak (ackFacts (2*k)).1 hp)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < run n :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right ..)
    (Nat.lt_of_lt_of_le (Reactor.payoff h) (fast n n))) (duration n)

end Cells

theorem twentyNinthLarge : 256 ≤ twentyNinthEntry :=
  Nat.le_trans twentyEighthLarge (Nat.le_of_lt twentyNinthWins)

namespace PlotScale
theorem thirtiethJump : unit twentyNinthEntry < thirtiethEntry :=
  Cells.lower (Nat.le_trans (by decide : 4 ≤ 256) twentyNinthLarge)
end PlotScale

theorem thirtiethWins : twentyNinthEntry < thirtiethEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyNinthLarge)) PlotScale.thirtiethJump


end
end TreeColors
