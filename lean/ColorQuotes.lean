import ColorFlatten

namespace TreeColors
noncomputable section
namespace Quotes

inductive Request where
  | stop
  | ask (go : Nat → Request)
open Request

def value : Request → Rate
  | stop => fun x => x+1
  | ask go => fun x =>
    let y := value (go 0) x
    value (go y) (x+y)

def level : Nat → Request → Request
  | 0 => fun s => ask (fun _ => s)
  | j+1 => fun s => ask (fun a => repeatOp (level j) a s)

def schedule (s : Request) := ask (fun y => repeatOp (level y) y s)
def cost (n : Nat) := value (repeatOp schedule n stop) n
end Quotes

def seventiethEntry := Quotes.cost sixtyNinthEntry

namespace Quotes
open Request Vectors

theorem gain (s) (x) : x < value s x := by
  induction s generalizing x with
  | stop => exact Nat.lt_succ_self _
  | ask g h => exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (h _ _)

theorem charge (s j x) : value (level (j+1) s) x =
    value (repeatOp (level j) (value s x) s) (x+value s x) := rfl

theorem step (s x) : value (schedule s) x =
    value (repeatOp (level (value s x)) (value s x) s) (x+value s x) := rfl

def leads (s : Request) (d : Nat) := ∀ x y, x ≤ y → finish d x ≤ value s y

theorem wait {d s} (q : leads s d) (k x y) (l : x ≤ y) :
    repeatOp (finish d) (k+1) x ≤ value (repeatOp (level 0) k s) y := by
  induction k generalizing x y with
  | zero => exact q x y l
  | succ k ih =>
    let z := repeatOp (finish d) (k+1) x
    let w := repeatOp (level 0) k s
    have h : z ≤ value w y := ih _ _ l
    have r := ih z (y+value w y) (by omega)
    exact Nat.le_trans (Register.more d z (show 1 ≤ k+1 by omega)) r

theorem up {d s} (q : leads s d) : leads (level 1 s) (d+1) := by
  intro x y l
  rw [charge]
  have g := gain s y
  exact Nat.le_trans (Register.more d x (show x+1 ≤ value s y + 1 by omega))
    (wait q _ _ _ (by omega))

theorem count (s d) : leads (repeatOp (level 1) d s) d := by
  induction d with
  | zero => exact fun _ _ h => Nat.lt_of_le_of_lt h (gain _ _)
  | succ _ ih => exact up ih

theorem second (s x) (h : 4 ≤ x) : PlotScale.unit (value s x) < value (level 2 s) x := by
  rw [charge]
  have g := gain s x
  have r := Reactor.payoff (by omega : 4 ≤ value s x)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r)
    (count s _ _ _ (Nat.le_add_left _ _))

theorem liftLevel (d s x) (h : 4 ≤ x) :
    Stair.layer d (value s x) < value (level (d+2) s) x := by
  induction d generalizing s x with
  | zero => exact second _ _ h
  | succ d ih =>
    let y := value s x
    have a : x < y := gain _ _
    let z := x+y
    have b : 4 ≤ z := by unfold z; omega
    have e (k) : repeatOp (Stair.layer d) k y <
        value (repeatOp (level (d+2)) k s) z := by
      induction k with
      | zero => exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (gain _ _)
      | succ k p =>
        have t := Stair.iterUp (Stair.grows d) (by omega : 4 ≤ y) k
        rw [repeatOp,repeatOp]
        exact Nat.lt_of_le_of_lt (Stair.mono d _ _ (by omega) (Nat.le_of_lt p)) (ih _ _ b)
    rw [show d+1+2=d+2+1 by omega,charge]
    exact e y

theorem large (s x) (h : 4 ≤ x) :
    Stair.layer (value s x-2) (value s x) < value (schedule s) x := by
  let y := value s x
  have g : x < y := gain _ _
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  rw [step]
  change Stair.layer (y-2) y < value (repeatOp (level y) y s) (x+y)
  conv => rhs; arg 1; arg 2; rw [e]
  rw [repeatOp]
  let v := repeatOp (level y) k s
  have a := gain v (x+y)
  have b := liftLevel (y-2) v (x+y) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ y)] at b
  exact Nat.lt_of_le_of_lt (Stair.mono _ _ _ (by omega) (by omega)) b

def pay (n i : Nat) := value (repeatOp schedule i stop) n

theorem advance {n} (h : 4 ≤ n) (i) :
    Stair.layer (pay n i-2) (pay n i) < pay n (i+1) := large _ _ h

theorem initial (n i) : n < pay n i := gain _ _
theorem order {n} (h : 4 ≤ n) : Increases (pay n) := by
  apply increasesOfStep
  intro i
  exact Nat.lt_trans (Stair.grows _ _ (Nat.le_trans h (Nat.le_of_lt (initial n i)))) (advance h i)

theorem growth {n} (h : 4 ≤ n) (i) : PlotScale.unit (pay n i) < pay n (i+1) := by
  have a := initial n i
  exact Nat.lt_of_le_of_lt (Stair.higher (r:=0) (by omega : 4 ≤ pay n i) (Nat.zero_le _)) (advance h i)

theorem double {n} (h : 4 ≤ n) : Plans.haul n < pay n 2 := by
  have u := initial n 0
  have a := PlotScale.rise h
  have b := Intervals.doubleNext h u
  have y := growth h 0
  have g : 2^n ≤ pay n 1 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt a))
      (Nat.le_trans b (Nat.le_of_lt y))
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Stair.mono _ _ _ h (Nat.le_of_lt (initial n 1)))
    (Stair.higher (by have := initial n 1;omega) (by omega))) (advance h 1)

theorem lower {n} (h : 4 ≤ n) :
    repeatOp PlotScale.unit (Plans.haul n) n < cost n := by
  have u := double h
  have y := initial n 2
  have a : n < Plans.haul n := Stair.grows _ _ h
  have b : repeatOp PlotScale.unit (Plans.haul n) n ≤ Stair.layer 1 (Plans.haul n) :=
    PlotScale.iterMono h (Nat.le_of_lt a) _
  have g := Stair.mono 1 _ _ (by omega : 4 ≤ Plans.haul n) (Nat.le_of_lt u)
  have w := Stair.higher (n:=pay n 2) (by omega) (show 1 ≤ pay n 2 - 2 by omega)
  have f := Nat.lt_of_le_of_lt (Nat.le_trans b (Nat.le_trans g w)) (advance h 2)
  exact Nat.lt_trans f (order h (by omega : 3 < n))
end Quotes

theorem sixtyNinthLarge : 256 ≤ sixtyNinthEntry :=
  Nat.le_trans sixtyEighthLarge (Nat.le_of_lt sixtyNinthWins)

namespace PlotScale
theorem seventiethJump :
    repeatOp unit (Plans.haul sixtyNinthEntry) sixtyNinthEntry < seventiethEntry :=
  Quotes.lower (Nat.le_trans (by decide) sixtyNinthLarge)
end PlotScale

theorem seventiethWins : sixtyNinthEntry < seventiethEntry := by
  have h := sixtyNinthLarge
  have b : sixtyNinthEntry < Plans.haul sixtyNinthEntry := Stair.grows _ _ (by omega)
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Plans.haul sixtyNinthEntry))
    PlotScale.seventiethJump

end
end TreeColors
