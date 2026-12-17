import ColorBeacons

namespace TreeColors
noncomputable section
namespace Beacons
open Ramsey Machine Scan OpenSet Expr PlotScale

def probe (v : Expr) := call zero (inc y) (call v zero v)
def shift := inc (inc (inc (inc z)))
def tall (p e v : Expr) : Box := ⟨p,e,Bid.proc,probe v⟩

theorem detects {n p e m v} (u : Eval p e n 0 0 m) (r : Size n (tall p e v))
    (g : Rate) (h : ∀ s, 4 ≤ g s) (a : ∀ b c, Eval Bid.proc v m b c (g c))
    {f} (w : steady n f) (i) : Stair.layer 1 (g (f i)) < f (i+1) := by
  have checks (t) (j) :
      Eval Bid.proc (probe v) m (total t j) (t 0) (total t j - Stair.layer 1 (g (t 0))) :=
    .run .lit (.up .vy) (.run (a _ _) .lit (a _ _) (Bid.outer (h _) _)) (Bid.sub _ _)
  have eq : fires n (tall p e v) = (fun t => t 1 ≤ Stair.layer 1 (g (t 0))) := by
    funext t
    apply propext
    constructor
    · rintro ⟨b,z,j,k⟩
      obtain rfl := unique z u
      have d := unique k (checks t j)
      exact Nat.le_trans (tailPrice t j) (Nat.le_of_sub_eq_zero d.symm)
    intro l
    have d := checks t 0
    rw [Nat.sub_eq_zero_of_le (show total t 0 ≤ _ from l)] at d
    exact ⟨_,u,0,d⟩
  have b := w.2 _ r
  rw [eq] at b
  exact forced w.1 (fun j => Stair.layer 1 (g j)) b i

def floor (n j) := repeatOp (Stair.layer 1) j (Machine.best n)
def chain (n) := floor n (n-1)

theorem base {n} (h : 256 ≤ n) : n < Machine.best n :=
  Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx

theorem ahead {n} (h : 256 ≤ n) (i) : n < floor n i :=
  Nat.lt_of_lt_of_le (base h) (Nat.le_trans (Nat.le_add_right _ _)
    (Stair.iterUp (Stair.grows 1) (by have := base h;omega) _))

theorem fast {n f} (h : 256 ≤ n) (v : steady n f) {j} (p : 0 < j) : floor n j < f j := by
  obtain ⟨a,b,c,t⟩ := (bestSpec (by omega : 2 ≤ n)).1
  have g := base h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  induction k with
  | zero =>
    exact detects t (v:=x)
      ⟨c,Nat.le_trans (by decide +kernel : cost Bid.proc + cost (probe x) ≤ 256) h⟩
      (fun _ => Machine.best n) (by intro;omega) (fun _ _ => .vx) v 0
  | succ k ih =>
    have a' := detects t (v:=shift)
      ⟨c,Nat.le_trans (by decide +kernel : cost Bid.proc + cost (probe shift) ≤ 256) h⟩
      (fun z => z+4) (by intro;omega) (fun _ _ => .up (.up (.up (.up .vz)))) v (k+1)
    specialize ih (Nat.succ_pos _)
    change floor n (k+1) < f (k+1) at ih
    have u := ahead h (k+1)
    exact Nat.lt_of_le_of_lt (Stair.mono 1 (floor n (k+1)) (f (k+1)+4) (by omega) (by omega)) a'

theorem lower {n} (h : 256 ≤ n) : repeatOp unit (chain n) n < start n := by
  obtain ⟨x,v,b⟩ := (first n).1
  have q := fast h v (show 0 < n by omega)
  rw [b] at q
  have m : n < chain n := ahead h _
  have e : floor n n = repeatOp unit (chain n) (chain n) := by
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rfl
  rw [e] at q
  exact Nat.lt_of_le_of_lt (iterMono (by omega) (Nat.le_of_lt m) _) q

end Beacons

theorem fiftyNinthLarge : 256 ≤ fiftyNinthEntry :=
  Nat.le_trans fiftyEighthLarge (Nat.le_of_lt fiftyNinthWins)

namespace PlotScale
theorem sixtiethJump : repeatOp unit (Beacons.chain fiftyNinthEntry) fiftyNinthEntry < sixtiethEntry :=
  Beacons.lower fiftyNinthLarge
end PlotScale

theorem sixtiethWins : fiftyNinthEntry < sixtiethEntry := by
  have h := fiftyNinthLarge
  have b : fiftyNinthEntry < Beacons.chain fiftyNinthEntry := Beacons.ahead h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Beacons.chain fiftyNinthEntry))
    PlotScale.sixtiethJump

end
end TreeColors
