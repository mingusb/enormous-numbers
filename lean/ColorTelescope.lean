import ColorArchives

/-! A stronger source of information determines how far to move in a
sequence of growth rules. Nothing in this construction tests the inequality. -/
namespace TreeColors
noncomputable section
namespace Levels
open Desk Summit

abbrev Source := Operator → Rate → Rate

def launch (V : Source) (a : Nat → Rule) : Rule :=
  fun U f n => a (U (V U f) n + 1) U f n

def expands (V : Source) :=
  ∀ {U}, Lift U → ∀ f {n}, 256 ≤ n → f n < U (V U f) n

variable {a : Nat → Rule} {b : Nat → Meter} {V : Source}

theorem Chain.overSource (r : Chain a b) (V : Source)
    {U} (u : Lift U) (f : Rate) {n} (h : 256 ≤ n) (v : 0 < f n)
    {p w} (l : depth p ≤ n) (s : Solves (V U f) p n w) :
    w < launch V a U f n := by
  have d (k) : k ≤ a k U f n := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (Outruns.more (r.rises k) u f h v)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (u _ h l s)) (d _)

theorem launchSound (r : Chain a b) (w : expands V) :
    Sound (launch V a) (traceAt b) := by
  constructor
  · intro U B e
    constructor
    · intro f n h p v l q
      exact ((r.works (U (V U f) n+1)).valid e).lifts f h l q
    · exact (r.sound.valid e).grows
    intro x d f h t y l
    have z : span x d ≤ U (V U f) y+1 :=
      Nat.le_trans (limitVal h t l) (Nat.le_succ_of_le (Nat.le_of_lt
        (w e.lifts f (Nat.le_trans h l))))
    exact weaken h (r.higher e.grows h d z)
      (((r.works (U (V U f) y+1)).valid e).tracks h t) y l
  · intro U u f n h z p v l q
    exact (r.works (U (V U f) n+1)).fast u f h z l q
  intro B e x h d
  exact r.sound.cover e h d

def boost (V : Source) (F : Maker) : Maker :=
  fun X T => launch V (fun k => repeatOp F k X T)
def liftGauge (G : ScaleMaker) : ScaleMaker :=
  fun Y P => traceAt (fun k => repeatOp G k Y P)

variable {F : Maker} {G : ScaleMaker} {X : Engine} {Y : Gauge}

theorem runOf (w : Builds F G) (e : Improves X Y) (k) :
    Improves (repeatOp F k X) (repeatOp G k Y) := by
  induction k with
  | zero => exact e
  | succ k ih => exact w.gives ih

theorem train (w : Builds F G) (e : Improves X Y) {T P} (t : Sound T P) :
    Chain (fun k => repeatOp F k X T) (fun k => repeatOp G k Y P) :=
  ⟨fun k => (runOf w e k).preserves t,
   fun k => w.further (runOf w e k) t,
   fun k => w.above (runOf w e k) t⟩

theorem boostOK (w : Builds F G) (q : expands V) :
    Builds (boost V F) (liftGauge G) := by
  constructor
  · intro X Y e
    constructor
    · intro T P t
      exact launchSound (train w e t) q
    · intro T P t U u f n h z p v l s
      exact (runOf w e (U (V U f) n+1)).outruns t u f h z l s
    intro T P t B z x h d
    exact (runOf w e (span x d)).taller t z h d
  · intro X Y T P e t U u f n h z p v l s
    exact Nat.lt_of_lt_of_le (w.further e t u f h z l s)
      ((train w e t).ascend u f h z (by omega : 1 ≤ U (V U f) n+1))
  intro X Y T P e t
  exact (train w e t).higherZero

end Levels

end
end TreeColors
