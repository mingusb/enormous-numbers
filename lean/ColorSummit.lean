import ColorBreakup

/-! A certificate at x is uniform for all inputs at least x. This permits
levels selected at run time, including by a call to the current oracle. -/
namespace TreeColors
noncomputable section
namespace Summit
open Altitude ArrowRows PlotScale Desk

def At (x d : Nat) (f : Rate) := ∀ y, x ≤ y → step (scale d) y < f y

def Track (a f : Rate) := ∀ x, 256 ≤ x → At x (a x) f
def Lift (U : Operator) := ∀ f, Escapes (U f) f

theorem ordered {x i j} (h : 256 ≤ x) (l : i ≤ j) :
    scale i x ≤ scale j x := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (scaleRises k h))

theorem weaken {x i j f} (h : 256 ≤ x) (l : i ≤ j) (a : At x j f) : At x i f := by
  intro y q
  have w := Nat.le_trans h q
  exact Nat.lt_of_le_of_lt (reps ⟨w,Nat.le_refl _⟩ (ordered w l)) (a y q)

theorem limitVal {x d y f} (h : 256 ≤ x) (a : At x d f) (q : x ≤ y) :
    step (scale d) x < f y :=
  Nat.lt_of_le_of_lt (reps ⟨h,q⟩ (shadowsAt d ⟨h,q⟩)) (a y q)

theorem lower {x d y f} (h : 256 ≤ x) (a : At x d f) (q : x ≤ y) :
    scale d y < f y := by
  have z := Stair.iterUp (Stair.grows 0)
    (Nat.le_trans (by decide) (Nat.le_trans h q) : 4 ≤ y) (scale d y)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) z) (a y q)

theorem above {x d y f} (h : 256 ≤ x) (a : At x d f) (q : x ≤ y) :
    y < f y :=
  Nat.lt_trans ((regular d).1 y (by omega)) (lower h a q)

theorem compare {x d f} (h : 256 ≤ x) (a : At x d f) (r) {t y} (j : x ≤ t) (l : t ≤ y) :
    tier (scale d) r t ≤ tier f r y := by
  induction r generalizing t y with
  | zero =>
    exact Nat.le_trans (shadowsAt d ⟨by omega,l⟩) (Nat.le_of_lt (lower h a (by omega)))
  | succ r ih =>
    have c := (tiers (regular d) r).1
    refine Nat.le_trans ((tiers (regular d) (r+1)).2 _ _ (by omega) l) ?_
    have k (i) : x ≤ repeatOp (tier (scale d) r) i y := Nat.le_trans (by omega : x ≤ y)
      (Nat.le_trans (Nat.le_add_right y i) (Stair.iterUp c (by omega : 4 ≤ y) i))
    have s (i) : repeatOp (tier (scale d) r) i y ≤ repeatOp (tier f r) i y := by
      induction i with
      | zero => exact Nat.le_refl _
      | succ i u => exact ih (k i) u
    exact s y

theorem next {x d f g} (h : 256 ≤ x) (a : At x d f) (e : Escapes g f) :
    At x (d+1) g := by
  intro y l
  have b : scale (d+1) y ≤ tier f (y/8) y := compare h a _ l (Nat.le_refl _)
  have t := (regular (d+1)).1 y (by omega)
  have q := (regular d).1 (tier f (y/8) y) (by omega)
  have w : fits y (tier f (y/8) y) := ⟨by omega,by omega⟩
  exact Nat.lt_trans (Nat.lt_of_le_of_lt
    (reps w (by omega : scale (d+1) y ≤ scale d (tier f (y/8) y)))
    (a _ (by omega))) (Desk.over e (by omega) (by omega : 6*(y/8)+2 ≤ y))

theorem climbing {U} (h : Lift U) {n} (w : 256 ≤ n) (f) {i j} (l : i ≤ j) :
    repeatOp U i f n ≤ repeatOp U j f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt
      (h _ w (p:=.ask) (by change 1 ≤ n;omega) (.ask : Run _ _ [n] [_])))

theorem strides {U} (e : Lift U) {x d f} (h : 256 ≤ x) (a : At x d f) (k) :
    At x (d+k) (repeatOp U k f) := by
  induction k with
  | zero => exact a
  | succ k ih => exact next h ih (e _)

theorem many {U} (e : Lift U) {f : Rate} {b : Rate}
    (p : ∀ n, 256 ≤ n → 1 ≤ b n) :
    Escapes (fun n => repeatOp U (b n) f n) f := by
  intro n h t v l a
  exact Nat.lt_of_lt_of_le (e f h l a) (climbing e h f (p n h))

theorem stage {U} (e : Lift U) {a f} (h : Track a f) :
    Track (fun x => a x+x) (fun n => repeatOp U n f n) := by
  intro x l y t
  exact Nat.lt_of_lt_of_le (strides e l (h x l) x y t)
    (climbing e (Nat.le_trans l t) f t)

def rank79 : Rate := fun _ => 2
def rank80 : Rate := fun x => rank79 x + x

theorem floor79 : Track rank79 Clocks.run :=
  fun _ h _ t => Altitude.stage79 (Nat.le_trans h t)

theorem floor80 : Track rank80 Breakup.run := stage Breakup.strict floor79

theorem escape80 : Escapes Breakup.run Clocks.run :=
  many (b:=id) Breakup.strict (fun n h => Nat.le_trans (by decide) h)

end Summit

namespace Summit
open ArrowRows Altitude

def Higher (a b : Rate) := ∀ x, 256 ≤ x → 2*a x < b x

def count (a : Rate) (x : Nat) := scale (a x) x

theorem transfer {f a} (p : Track a f) {x y} (w : fits x y) :
    fits (step (count a) x) (f y) ∧ step (count a) x < f y := by
  have h := limitVal w.1 (p x w.1) w.2
  have t := Stair.iterUp (Stair.grows 0) (Nat.le_trans (by decide) w.1 : 4 ≤ x)
    (count a x)
  exact ⟨⟨Nat.le_trans w.1 (Nat.le_trans (Nat.le_add_right _ _) t),Nat.le_of_lt h⟩,h⟩

theorem strictCount {a b} (u : Higher a b) {x} (h : 256 ≤ x) : count a x < count b x := by
  have j := u x h
  exact Nat.lt_of_lt_of_le (scaleRises (a x) h)
    (ordered h (by omega : a x+1 ≤ b x))

theorem higher80 : Higher rank79 rank80 := by
  intro x h
  simp only [rank79,rank80]
  omega

end Summit

def eightiethEntry := Breakup.run seventyNinthEntry

theorem Altitude.stage80 : Altitude.Clears 3 Breakup.run :=
  Altitude.advance Altitude.stage79 (Summit.escape80)

namespace PlotScale
theorem eightiethJump :
    repeatOp unit (Summit.count Summit.rank80 seventyNinthEntry) seventyNinthEntry < eightiethEntry :=
  Summit.floor80 _ seventyNinthLarge _ (Nat.le_refl _)
end PlotScale

theorem eightiethWins : seventyNinthEntry < eightiethEntry :=
  Altitude.wins Altitude.stage80 seventyNinthLarge

theorem eightiethWider : Altitude.Wider seventyEighthEntry seventyNinthEntry eightiethEntry :=
  Altitude.wider Altitude.stage80 seventyEighthLarge seventyNinthWins

theorem eightiethLarge : 256 ≤ eightiethEntry :=
  Nat.le_trans seventyNinthLarge (Nat.le_of_lt eightiethWins)

end
end TreeColors
