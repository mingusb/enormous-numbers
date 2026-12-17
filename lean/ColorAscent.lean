import ColorAltitude

namespace TreeColors
noncomputable section
namespace Desk
open Cmd Altitude

def body (p : Cmd) := seq (seq dec swap) (seq (call p) swap)
def raise (p : Cmd) := seq dup (seq (loop (body p)) del)
def nested : Nat → Cmd
  | 0 => ask
  | r+1 => raise (nested r)

theorem raised (p) : depth (raise p) ≤ depth p + 6 := by
  simp only [raise,body,depth]
  omega

theorem short (r) : depth (nested r) ≤ 6*r+1 := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    have t := raised (nested r)
    rw [nested]
    omega

theorem cycling {f p g} (s : ∀ i, Solves f p i (g i)) (i x : Nat) :
    Run f (loop (body p)) [i,x] [0,repeatOp g i x] := by
  induction i generalizing x with
  | zero => exact .done
  | succ i ih =>
    rw [Vectors.turn]
    exact .more (.seq (.seq .dec .swap) (.seq (.call (s x)) .swap)) (ih (g x))

theorem realizes (f : Rate) (r x : Nat) :
    Solves f (nested r) x (tier f r x) := by
  induction r generalizing x with
  | zero => exact .ask
  | succ r ih => exact .seq .dup (.seq (cycling ih x x) .del)

theorem over {g f} (u : Escapes g f) {x r} (h : 256 ≤ x) (a : 6*r+2 ≤ x) :
    f (tier f r x) < g x := by
  have b := short r
  exact u h (p:=seq (nested r) ask) (by simp only [depth];omega)
    (.seq (realizes f r x) .ask)

theorem iteratePrevious {g f} (u : Escapes g f) {n} (h : 256 ≤ n) :
    repeatOp f (f n) n < g n := by
  let p := seq (seq dup ask) (seq (loop (body ask)) del)
  have l : depth p ≤ n := Nat.le_trans (by decide : depth p ≤ 256) h
  have a : ∀ i, Solves f ask i (f i) := fun _ => .ask
  exact u h l (.seq (.seq .dup .ask) (.seq (cycling a _ _) .del))
end Desk

namespace Altitude
open ArrowRows PlotScale

theorem high {f d} (c : Clears d f) {n} (h : 256 ≤ n) :
    scale d n < f n := by
  have z := Stair.iterUp (Stair.grows 0) (Nat.le_trans (by decide) h : 4 ≤ n) (scale d n)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) z) (c h)

theorem climbTier {d f} (c : Clears d f) (r) {x y} (h : fits x y) :
    tier (scale d) r x ≤ tier f r y := by
  induction r generalizing x y with
  | zero => exact Nat.le_trans (shadowsAt d h) (Nat.le_of_lt (high c (Nat.le_trans h.1 h.2)))
  | succ r ih =>
    have a := (tiers (regular d) r).1
    refine Nat.le_trans ((tiers (regular d) (r+1)).2 _ _ (Nat.le_trans (by decide) h.1) h.2) ?_
    have z : fits y y := ⟨Nat.le_trans h.1 h.2,Nat.le_refl _⟩
    exact (folds (g:=tier (scale d) r) (a:=tier f r) (fun w => ih w)
      (fun i b => Nat.le_of_lt (a i (by omega))) z y).2

theorem advance {d f g} (c : Clears d f) (e : Desk.Escapes g f) : Clears (d+1) g := by
  intro n h
  have v : scale (d+1) n ≤ tier f (n/8) n := climbTier c _ ⟨h,Nat.le_refl _⟩
  have b := (regular (d+1)).1 n (by omega)
  have a := c (by omega : 256 ≤ tier f (n/8) n)
  have t := (regular d).1 _ (by omega : 4 ≤ tier f (n/8) n)
  have w : fits n (tier f (n/8) n) := ⟨h,by omega⟩
  exact Nat.lt_trans (Nat.lt_of_le_of_lt
    (reps w (by omega : scale (d+1) n ≤ scale d (tier f (n/8) n))) a)
    (Desk.over e h (by omega : 6*(n/8)+2 ≤ n))

end Altitude

end
end TreeColors
