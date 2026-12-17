import ColorReactor

/-! An explicit firing order. No zero-test or priority rule occurs
in the network. The strategy chooses when to switch phases. -/
namespace TreeColors
noncomputable section
namespace Reactor
open Mark Rewrite Vectors

def pile (k m : Nat) (s : Rate) := repeatOp (put k) m s
def Goes (n : Nat) (x y : Mark) := ∃ i, Path (React n) i x y

variable {n : Nat} {x y z : Mark}

theorem Goes.next (r : Goes n x y) (t : Goes n y z) : Goes n x z := by
  obtain ⟨_,p⟩ := r
  obtain ⟨_,q⟩ := t
  exact ⟨_,chain p q⟩

theorem once (e : React n x y) : Goes n x y := ⟨1,.via e .stay⟩

theorem heat (n k a b s) :
    Goes n (hot k a b s) (cold 0 (a+b) (pile k (a+1) s)) := by
  induction a generalizing b s with
  | zero => rw [Nat.zero_add]; exact once .switch
  | succ a ih =>
    rw [show a+1+b=a+(b+1) by omega]
    unfold pile
    rw [turn]
    exact (once .transfer).next (ih _ _)

theorem cool (n a b s) : Goes n (cold a b s) (idle (a+b) 0 s) := by
  induction b generalizing a with
  | zero => exact once .reset
  | succ b ih =>
    rw [show a+(b+1)=a+1+b by omega]
    exact (once .returnOne).next (ih _)

theorem full (d) (h : d ≤ n) (a s) :
    Goes n (idle a 0 (put d s)) (idle (finish d a) 0 s) := by
  induction d generalizing a s with
  | zero => exact once .release
  | succ d ih =>
    have fire (m b) : Goes n (idle b 0 (pile d m s)) (idle (repeatOp (finish d) m b) 0 s) := by
      induction m generalizing b with
      | zero => exact ⟨0,.stay⟩
      | succ m v =>
        rw [turn (finish d)]
        exact (ih (by omega) _ _).next (v _)
    have z := ((once (React.activate (n:=n) (k:=d) (a:=a) (b:=0) (r:=s) (by omega))).next
      (heat n d a 0 s)).next (cool n 0 a _)
    rw [Nat.zero_add] at z
    exact z.next (fire (a+1) a)

def stores : Mark → Nat
  | idle a b _ | hot _ a b _ | cold a b _ => a+b

theorem output {m} (p : Path (React n) m x y) : stores y ≤ stores x + m := by
  induction p with
  | stay => exact Nat.le_refl _
  | via e _ ih => cases e <;> simp only [stores] at * <;> omega

theorem payoff {n} (h : 4 ≤ n) : PlotScale.unit n + n < finish n n := by
  let r := n-3
  let t := repeatOp (finish (0+r+2)) n n
  have p : arrows n (r+1) n ≤ t :=
    compareRepeats (grows (0+r)) (scale h r 0) (by omega : 1 ≤ n) (Nat.le_refl n) n
  have q : n ≤ t := longer (grows (0+r)) _ (Nat.zero_le _)
  have u : t+t+1 ≤ finish (0+r+3) n := by
    rw [finish]; exact double (0+r+1) t
  rw [show 0+r+3=n by unfold r; omega] at u
  rw [show r+1=n-2 by unfold r; omega] at p
  unfold PlotScale.unit
  omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < total n := by
  obtain ⟨m,t⟩ := full n (Nat.le_refl n) n noneLeft
  have g : m < total n := Census.more (finite n) (stops n _ _ _) t
  have v := output t
  simp only [stores,Nat.add_zero] at v
  have p := payoff h
  omega

end Reactor

theorem sixteenthLarge : 256 ≤ sixteenthEntry :=
  Nat.le_trans fifteenthLarge (Nat.le_of_lt sixteenthWins)

namespace PlotScale

theorem seventeenthJump : unit sixteenthEntry < seventeenthEntry :=
  Reactor.lower (Nat.le_trans (by decide : 4 ≤ 256) sixteenthLarge)

end PlotScale

theorem seventeenthWins : sixteenthEntry < seventeenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 256) sixteenthLarge))
    PlotScale.seventeenthJump

end
end TreeColors
