import ColorTrials

/-! Each altitude starts a new diagonal hierarchy. Its seed is the
strongest arrow-only count on the preceding row. -/
namespace TreeColors
noncomputable section
namespace Altitude
open PlotScale ArrowRows

def Fast (f : Rate) := ∀ x, 4 ≤ x → x < f x
def Regular (f : Rate) := Fast f ∧ Calculus.Bounds f f

theorem repeats {f g : Rate} (h : Fast f) (m : Calculus.Bounds f g)
    {i j x y} (l : 4 ≤ x) (b : x ≤ y) (e : i ≤ j) :
    repeatOp f i x ≤ repeatOp g j y :=
  Calculus.repeatBound m (fun _ w => Nat.le_of_lt (h _ w)) l b e

theorem base : Regular Y := by
  have u : Fast unit := fun _ h => rise h
  have q : Regular Q := by
    constructor
    · intro x h
      exact steps h (Nat.lt_trans (by omega : 0 < x) (rise h))
    exact fun _ _ h l => repeats u (Stair.mono 0) h l (monotone h l)
  have z : Fast Z := fun x h => Nat.lt_of_lt_of_le (by omega : x < x+(x+1))
    (Stair.iterUp q.1 h (x+1))
  constructor
  · intro x h
    have a := z x h
    exact Nat.lt_of_lt_of_le (by omega : x < Z x + x)
      (Stair.iterUp (Stair.grows 1) (by omega : 4 ≤ Z x) x)
  intro x y h l
  have := z x h
  exact repeats (Stair.grows 1) (Stair.mono 1) (by omega : 4 ≤ Z x)
    (repeats q.1 q.2 h l (Nat.succ_le_succ l)) l

def tier (f : Rate) : Nat → Rate
  | 0 => f
  | k+1 => fun x => repeatOp (tier f k) x x

def scale : Nat → Rate
  | 0 => Y
  | d+1 => fun x => tier (scale d) (x/8) x

theorem tiers {f} (a : Regular f) (r) : Regular (tier f r) := by
  induction r with
  | zero => exact a
  | succ r ih =>
    constructor
    · intro x h
      exact Nat.lt_of_lt_of_le (by omega : x < x+x) (Stair.iterUp ih.1 h x)
    exact fun _ _ h l => repeats ih.1 ih.2 h l l

theorem strictTier {f} (a : Regular f) (r) {x} (h : 4 ≤ x) :
    tier f r x < tier f (r+1) x := by
  have v := (tiers a r).1 x h
  have b := Stair.iterUp (tiers a r).1 (by omega : 4 ≤ tier f r x) (x-1)
  change tier f r x < repeatOp (tier f r) x x
  conv => rhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ x)]
  rw [Vectors.turn]
  omega

theorem up {f} (a : Regular f) {x i j} (h : 4 ≤ x) (s : i ≤ j) :
    tier f i x ≤ tier f j x := by
  induction s with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (strictTier a j h))

theorem regular (d) : Regular (scale d) := by
  induction d with
  | zero => exact base
  | succ d ih =>
    refine ⟨fun x h => (tiers ih (x/8)).1 x h,?_⟩
    intro x y h l
    exact Nat.le_trans (up ih h (by omega : x/8 ≤ y/8)) ((tiers ih _).2 _ _ h l)

theorem scaleRises (d) {x} (h : 256 ≤ x) :
    scale d x < scale (d+1) x :=
  Nat.lt_of_lt_of_le (strictTier (regular d) 0 (by omega : 4 ≤ x))
    (up (regular d) (by omega : 4 ≤ x) (by omega : 1 ≤ x/8))

theorem shadowsAt (d) : shadows (scale d) (scale d) :=
  fun w => (regular d).2 _ _ (Nat.le_trans (by decide) w.1) w.2

def Clears (d : Nat) (g : Rate) := ∀ {n}, 256 ≤ n → step (scale d) n < g n

theorem start : Clears 0 CircuitTowers.moves := by
  intro n h
  exact Nat.lt_of_le_of_lt (reps ⟨h,Nat.le_refl _⟩ (deep ⟨h,Nat.le_refl _⟩))
    (CircuitTowers.lower h)
end Altitude

end
end TreeColors
