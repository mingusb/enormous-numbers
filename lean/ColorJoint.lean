import ColorExchange

namespace TreeColors
noncomputable section
namespace Levels
open Exchange Summit Desk

/-- The additional rules available at odd addresses can themselves
depend on the operator and the incoming oracle. -/
abbrev Library := Operator → Rate → Cmd → Rate

def calls (H : Library) (U : Operator) (f : Rate) := hub f (H U f)
def seasons (H : Library) (U : Operator) (f : Rate) (n : Nat) :=
  U (calls H U f) n + 1
def react (H : Library) (T : Rule) : Rule :=
  fun U f n => repeatOp (T U) (seasons H U f n) f n

def useScale (P : Meter) : Meter := fun B => sweep (P B)

variable {H : Library} {T : Rule} {P : Meter} {U : Operator}

theorem seasonsLong (w : Lift U) (H f) {n} (h : 256 ≤ n) :
    f n + 1 < seasons H U f n := by
  exact Nat.succ_lt_succ
    (w (calls H U f) h (Nat.le_trans (by decide : depth fetch ≤ 256) h)
      (fetches f (H U f) n))

theorem lengthGain (u : Lift U) (f) {n} (h : 256 ≤ n) (k) :
    f n+k ≤ repeatOp U k f n := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.lt_of_le_of_lt ih
      (u _ h (p:=.ask) (by change 1 ≤ n;omega) (.ask : Run _ _ [n] [_]))

theorem joint (t : Sound T P) (w : Lift U) (H f) :
    Escapes (react H T U f) (calls H U f) := by
  intro n h p v l a
  have y := lengthGain (t.acts w) f h (seasons H U f n)
  have b := w (calls H U f) h l a
  have r : U (calls H U f) n < seasons H U f n := Nat.lt_succ_self _
  exact Nat.lt_of_lt_of_le (Nat.lt_trans b r) (Nat.le_trans (Nat.le_add_left _ _) y)

theorem overSingle (t : Sound T P) (H) : Outruns (react H T) T := by
  intro U w f n h z p v l a
  have r := seasonsLong w H f h
  exact Nat.lt_of_lt_of_le (t.acts w (T U f) h l a)
    (climbing (t.acts w) h f (by omega : 2 ≤ seasons H U f n))

theorem retain (t : Sound T P) (H) : Sound (react H T) (useScale P) := by
  constructor
  · intro U B e
    have r := t.valid e
    refine ⟨fun f => many (b:=seasons H U f) r.lifts
      (fun n _ => Nat.succ_le_succ (Nat.zero_le _)),
      (unfoldRoom r).grows,?_⟩
    intro x d f h a y l
    exact Nat.lt_of_lt_of_le ((unfoldRoom r).tracks h a y l)
      (climbing r.lifts (Nat.le_trans h l) f (Nat.le_of_lt (seasonsLong e.lifts H f
        (Nat.le_trans h l))))
  · intro U u f n h j p v l a
    exact Nat.lt_trans (t.fast u f h j l a) (Outruns.more (overSingle t H) u f h j)
  intro B u x h d
  exact Nat.le_trans (t.cover u h d)
    (Nat.le_of_lt (sweepHigher (Taller.preserve t.advances u) h d))

end Levels

end
end TreeColors
