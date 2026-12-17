import ColorWaiting

namespace TreeColors
noncomputable section
namespace Revision
open Query Machine Scan Expr PlotScale

def rule := test z (call x zero x) (test y x (dec x))
def counter (p e : Expr) : Box := ⟨p,e,routine,rule⟩
def amount (m : Nat) := repeatOp unit m m
def state (m : Nat) (v : Tape) : Rate
  | 0 => m
  | t+1 => left (amount m) v t

theorem realize {p e n m} (h : 4 ≤ m) (a : Eval p e n 0 0 m) (v : Tape) :
    runs n (counter p e) v (state m v) := by
  refine ⟨a,?_⟩
  rintro (_|t)
  · exact .yes .vz (.run .vx .lit .vx (outerRun h _))
  change Eval routine rule _ (v (t+1)).toNat _ (left (amount m) v (t+1))
  rw [left]
  cases v (t+1) with
  | false => exact .no .vz (.yes .vy .vx)
  | true => exact .no .vz (.no .vy (.down .vx))

theorem optimal {p e n m} (u : Size n (counter p e)) (h : 4 ≤ m) (a : Eval p e n 0 0 m) :
    score n (counter p e) (amount m) := by
  refine ⟨u,⟨mimic _,⟨fun _ _ _ l => congrArg bit (prefixOK _ l),?_⟩,
    fun v t => Nat.le_trans (Nat.le_add_right _ _) (economical _ v t)⟩,?_⟩
  · intro v
    refine ⟨_,realize h a v,1,?_⟩
    rintro (_|t) l
    · omega
    rfl
  rintro j ⟨f,⟨c,z⟩,b⟩
  have v : right (amount m) f := by
    intro w
    obtain ⟨s,r,i,g⟩ := z w
    obtain rfl := determinate r (realize h a w)
    refine ⟨i+1,?_⟩
    rintro (_|t) l
    · omega
    exact g _ (by omega)
  obtain ⟨w,t,o⟩ := necessary c v
  exact Nat.le_trans o (b w t)

theorem lower {n} (h : 64 ≤ n) : repeatOp unit (Machine.best n) n < worst n := by
  obtain ⟨p,e,l,b⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have r := optimal (p:=p) (e:=e) (n:=n)
    ⟨l,Nat.le_trans (by decide +kernel : cost routine + cost rule ≤ 64) h⟩ (by omega) b
  obtain ⟨m,u⟩ := ceiling n
  have q : Peak (fun k => ∃ a, score n a k) (worst n) := hasPeak u ⟨_,_,r⟩
  have z := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at z
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self z) (q.2 _ ⟨_,r⟩)

end Revision

theorem fiftyFourthLarge : 256 ≤ fiftyFourthEntry :=
  Nat.le_trans fiftyThirdLarge (Nat.le_of_lt fiftyFourthWins)

namespace PlotScale
theorem fiftyFifthJump :
    repeatOp unit (Machine.best fiftyFourthEntry) fiftyFourthEntry < fiftyFifthEntry :=
  Revision.lower (Nat.le_trans (by decide) fiftyFourthLarge)
end PlotScale

theorem fiftyFifthWins : fiftyFourthEntry < fiftyFifthEntry := by
  have h := fiftyFourthLarge
  have b : fiftyFourthEntry < Machine.best fiftyFourthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fiftyFourthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fiftyFourthEntry))
    PlotScale.fiftyFifthJump

end
end TreeColors
