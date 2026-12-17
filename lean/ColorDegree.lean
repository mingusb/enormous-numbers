import ColorBook

namespace TreeColors
noncomputable section
namespace Identity
open Tag Rewrite Cells

def Goes (n) (x y) := ∃ k, Path (Apply (program n)) k x y
variable {n k : Nat} {a b c : Item}

theorem Goes.thenGo (p : Goes n a b) (q : Goes n b c) : Goes n a c := by
  obtain ⟨_,u⟩ := p
  obtain ⟨_,v⟩ := q
  exact ⟨_,chain u v⟩

theorem single (e) (h : e ∈ program n) (u v) :
    Goes n (put u v e.1) (put u v e.2) :=
  ⟨1,.via ⟨e,h,_,_,rfl,rfl⟩ .stay⟩

theorem aux (l : k < 2*n) (e) (h : e ∈ stage k) (u v) :
    Goes n (put u v e.1) (put u v e.2) :=
  single e (List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr l,h⟩))) u v

theorem full (h : k ≤ 2*n) (s : Word) (j) :
    Goes n (work k,s,data j) (ready,s,data (ack k j)) := by
  induction k generalizing j s with
  | zero =>
    rw [ack,show data (j+1) = 0 :: data j by simp [data,List.replicate_succ]]
    exact single ((work 0,[],[]),(ready,[],[0])) (List.mem_append_left _
      List.mem_cons_self) s (data j)
  | succ k ih =>
    induction j generalizing s with
    | zero =>
      exact Goes.thenGo (aux h ((work (k+1),[],[1]),(work k,[],[0,1]))
        (by simp [stage]) s []) (ih (by omega) s 1)
    | succ j r =>
      rw [show data (j+1) = 0 :: data j by simp [data,List.replicate_succ]]
      have g := aux h ((work (k+1),[],[0]),(work (k+1),[k+1],[]))
        (by simp [stage]) s (data j)
      have t := aux h ((ready,[k+1],[]),(work k,[],[]))
        (by simp [stage]) s (data (ack (k+1) j))
      exact g.thenGo ((r ((k+1)::s)).thenGo (t.thenGo (ih (by omega) _ _)))

theorem erase (n j) : Goes n (sweep,[],data j) final := by
  induction j with
  | zero =>
    exact single ((sweep,[],[1]),(halt,[],[])) (List.mem_append_left _
      (by simp [basics])) [] []
  | succ j ih =>
    rw [show data (j+1) = 0 :: data j by simp [data,List.replicate_succ]]
    exact (single ((sweep,[],[0]),(sweep,[],[])) (List.mem_append_left _
      (by simp [basics])) [] (data j)).thenGo ih

theorem invoice (n : Nat) : ack (2*n) n + 3 ≤ width n := by
  let y : Item := (ready,[0],data (ack (2*n) n))
  let z : Item := (sweep,[],data (ack (2*n) n))
  obtain ⟨j,p⟩ := (show Goes n (start n) y from full (Nat.le_refl _) _ _)
  have e : Apply (program n) y z :=
    ⟨((ready,[0],[]),(sweep,[],[])),List.mem_append_left _ (by simp [basics]),
      [],data (ack (2*n) n),rfl,rfl⟩
  obtain ⟨i,a⟩ := erase n (ack (2*n) n)
  obtain ⟨b,m⟩ := minimal (budget n) (telescope (chain p (.via e a)))
  have l := toll (deterministic n) (finished n) p ⟨_,e⟩ m.2.1
  have r := (exactWidth n).2 b ⟨_,_,m⟩
  simp [degree,y,data] at l
  omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < width n := by
  have e := invoice n
  have a := Cells.fast n n
  have r := Reactor.payoff h
  omega

end Identity

theorem fortySecondLarge : 256 ≤ fortySecondEntry :=
  Nat.le_trans fortyFirstLarge (Nat.le_of_lt fortySecondWins)

namespace PlotScale
theorem fortyThirdJump : unit fortySecondEntry < fortyThirdEntry :=
  Identity.lower (Nat.le_trans (by decide : 4 ≤ 256) fortySecondLarge)
end PlotScale

theorem fortyThirdWins : fortySecondEntry < fortyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortySecondLarge)) PlotScale.fortyThirdJump

end
end TreeColors
