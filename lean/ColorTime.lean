import ColorRealize

/-! A single input-independent program first computes an iteration
count, then exposes that many separate iterator contractions. -/
namespace TreeColors
noncomputable section
namespace Calculus
open Ty Code Rewrite PlotScale
local infixl:68 " ⬝ " => Code.app

def loop (p k : Code) := feed (feed (feed (hold iter) ident) (hold p)) k
def raiseBy (p) := loop p ident
def clock := loop arrowCode (raiseBy (raiseBy arrowCode))
def timer := feed (hold (iter ⬝ zero ⬝ ident)) clock
def lift (f : Rate) := fun x => repeatOp f x x
def tally (x) := repeatOp diagonalArrow (lift (lift diagonalArrow) x) x

theorem loopingCode {p k f g} (u : Works NN p f) (v : Works NN k g) :
    Works NN (loop p k) (fun x => repeatOp f (g x) x) :=
  ((((iterate nat).holdAt nat).feeding (identityAt nat)).feeding (u.holdAt nat)).feeding v

theorem liftCode {p f} (u : Works NN p f) : Works NN (raiseBy p) (lift f) :=
  loopingCode u (identityAt nat)

theorem exactClock : Works NN clock tally :=
  loopingCode arrowWorks (liftCode (liftCode arrowWorks))

theorem timerType : Typed timer NN :=
  ((((iterate nat).ap (marks 0)).ap (identityAt nat)).holdAt nat).feeding exactClock |>.typed

theorem budget : size timer ≤ 256 := by decide +kernel

theorem burn (k : Nat) :
    ∃ y, Path Forward k (iter ⬝ zero ⬝ ident ⬝ numeral k) y := by
  induction k with
  | zero => exact ⟨_,.stay⟩
  | succ k ih =>
    obtain ⟨y,g⟩ := ih
    exact ⟨_,.via Step.more (inRight ident g)⟩

theorem timerRun (n : Nat) :
    ∃ k, tally n < k ∧ ∃ y, Path Forward k (timer ⬝ numeral n) y := by
  obtain ⟨m,b⟩ := (show Leads (clock ⬝ numeral n) (numeral (tally n))
    from (exactClock.ap (marks n)).real)
  obtain ⟨y,e⟩ := burn (tally n)
  have p := chain (inRight (iter ⬝ zero ⬝ ident) b) e
  exact ⟨m+tally n+1+1,by omega,y,.via Step.dist (.via (Step.left Step.drop) p)⟩

def Bounds (f g : Rate) := ∀ x y, 4 ≤ x → x ≤ y → f x ≤ g y

theorem repeatBound {f g : Rate} (h : Bounds f g) (s : ∀ i, 4 ≤ i → i ≤ f i)
    {x y} (u : 4 ≤ x) (v : x ≤ y) {j k : Nat} (l : j ≤ k) :
    repeatOp f j x ≤ repeatOp g k y := by
  have a (i) : 4 ≤ repeatOp f i x := by
    induction i with
    | zero => exact u
    | succ i ih => exact Nat.le_trans ih (s _ ih)
  have b (i) : repeatOp f i x ≤ repeatOp g i y := by
    induction i with
    | zero => exact v
    | succ i ih => exact h _ _ (a i) ih
  induction l with
  | refl => exact b j
  | @step m _ ih => exact Nat.le_trans (s _ (a j)) (h _ _ (a j) ih)

theorem timerBound {n} (h : 4 ≤ n) : repeatOp unit (Radix.window n) n ≤ tally n := by
  have a : Bounds unit diagonalArrow := fun x y t l => Nat.le_trans (monotone t l)
    (levels (by omega : 2 ≤ y) (Nat.sub_le _ 2) y)
  have z : ∀ i, 4 ≤ i → i ≤ unit i := fun _ u => Nat.le_of_lt (rise u)
  have b : Bounds Radix.towerStep (lift diagonalArrow) := fun _ _ t l => repeatBound a z t l l
  have c : ∀ i, 4 ≤ i → i ≤ Radix.towerStep i :=
    fun i u => Nat.le_of_lt (steps u (by omega : 0 < i))
  exact repeatBound a z h (Nat.le_refl _)
    (repeatBound b c h (Nat.le_refl _) (Nat.le_refl _))

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (Radix.window n) n < run n := by
  obtain ⟨k,r,y,p⟩ := timerRun n
  have s := (attained (by omega : 1 ≤ n)).2 k
    ⟨timer,y,Nat.le_trans budget h,timerType,p⟩
  exact Nat.lt_of_le_of_lt (timerBound (by omega : 4 ≤ n)) (Nat.lt_of_lt_of_le r s)

end Calculus

theorem fifteenthLarge : 256 ≤ fifteenthEntry := by
  have h := thirteenthLarge
  have a : 256 ≤ thirteenthEntry * thirteenthEntry :=
    Nat.le_trans (by decide : 256 ≤ 64*64) (Nat.mul_le_mul h h)
  have b : 256 ≤ PlotScale.unit thirteenthEntry :=
    Nat.le_trans a (PlotScale.levels (by omega : 2 ≤ thirteenthEntry) (Nat.zero_le _) _)
  exact Nat.le_trans b (Nat.le_of_lt (Nat.lt_trans PlotScale.fourteenthJump fifteenthWins))

namespace PlotScale

theorem sixteenthJump : repeatOp unit (Radix.window fifteenthEntry) fifteenthEntry < sixteenthEntry :=
  Calculus.lower fifteenthLarge

end PlotScale

theorem sixteenthWins : fifteenthEntry < sixteenthEntry := by
  have h : 4 ≤ fifteenthEntry := Nat.le_trans (by decide : 4 ≤ 256) fifteenthLarge
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) h) (Radix.whole h))) PlotScale.sixteenthJump

end
end TreeColors
