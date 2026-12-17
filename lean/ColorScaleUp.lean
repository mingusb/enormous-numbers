import ColorCoins

/-! Controllers build new operators from a given operator. We compare two
controllers on the very same operator, starting oracle and argument. -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk

abbrev Rule := Operator → Operator
abbrev Meter := Index → Index

def amplify (T : Rule) : Rule :=
  fun U f n => repeatOp T (f n+1) U f n

def reflect (P : Meter) : Meter :=
  fun B x d => repeatOp P (span x d) B x d

def Outruns (T S : Rule) :=
  ∀ {U}, Lift U → ∀ (f : Rate) {n}, 256 ≤ n → 0 < f n →
    ∀ {p v}, depth p ≤ n → Solves (S U f) p n v → v < T U f n

def Taller (P Q : Meter) :=
  ∀ {B}, Gaining B → ∀ {x}, 256 ≤ x → ∀ d, Q B x d < P B x d

structure Sound (T : Rule) (P : Meter) : Prop where
  valid : ∀ {U B}, Measures U B → Measures (T U) (P B)
  fast : Outruns T id
  cover : ∀ {B}, Gaining B → ∀ {x}, 256 ≤ x → ∀ d, sweep B x d ≤ P B x d

theorem passage : Sound corridor sweep := by
  refine ⟨fun e => unfoldRoom e,?_,by intros;exact Nat.le_refl _⟩
  intro U u f n h j p v t z
  exact Nat.lt_of_lt_of_le (u (U f) h t z)
    (climbing u h f (by omega : 2 ≤ f n+1))

variable {T S : Rule} {P Q : Meter}

theorem Outruns.more (e : Outruns T S) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (j : 0 < f n) : S U f n < T U f n :=
  e u f h j (p:=.ask) (by change 1 ≤ n;omega) .ask

theorem sweepHigher : Taller sweep id := by
  intro B b x h d
  have u := spanBound h d
  have r (k) (l : 2 ≤ k) : B x d < repeatOp (B x) k d := by
    induction l with
    | refl => exact b x h (B x d)
    | step _ ih => exact Nat.lt_trans ih (b x h _)
  exact r (span x d) (by omega)

theorem Sound.advances (t : Sound T P) : Taller P id :=
  by
  intro B b x h d
  exact Nat.lt_of_lt_of_le (sweepHigher b h d) (t.cover b h d)

theorem Taller.preserve (s : Taller P id) {B} (b : Gaining B) :
    Gaining (P B) :=
  fun x h d => Nat.lt_trans (b x h d) (s b h d)

theorem Sound.acts (t : Sound T P) {U} (u : Lift U) :
    Lift (T U) := (t.valid (basic u)).lifts

theorem manyMeasures (t : Sound T P) {U B} (e : Measures U B) (k) :
    Measures (repeatOp T k U) (repeatOp P k B) := by
  induction k with
  | zero => exact e
  | succ _ ih => exact t.valid ih

theorem manyGains (t : Taller P id) {B} (b : Gaining B) (k) :
    Gaining (repeatOp P k B) := by
  induction k with
  | zero => exact b
  | succ _ ih => exact t.preserve ih

theorem upMeters (t : Taller P id) {B} (b : Gaining B) {x}
    (h : 256 ≤ x) (d) {i j} (l : i ≤ j) :
    repeatOp P i B x d ≤ repeatOp P j B x d := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t (manyGains t b k) h d))

theorem upRules (t : Sound T P) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (z : 0 < f n) {i j} (l : i ≤ j) :
    repeatOp T i U f n ≤ repeatOp T j U f n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt
      (Outruns.more t.fast (manyMeasures t (basic u) k).lifts f h z))

theorem leap (t : Sound T P) : Outruns (amplify T) T := by
  intro U u f n h z p v l a
  exact Nat.lt_of_lt_of_le (t.fast (t.acts u) f h z l a)
    (upRules t u f h z (by omega : 2 ≤ f n+1))

theorem leapMeter (t : Taller P id) : Taller (reflect P) P := by
  intro B b x h d
  have j := spanBound h d
  exact Nat.lt_of_lt_of_le (t (t.preserve b) h d)
    (upMeters t b h d (by omega : 2 ≤ span x d))

theorem faster (t : Sound T P) : Sound (amplify T) (reflect P) := by
  have k : Taller (reflect P) P := leapMeter t.advances
  constructor
  · intro U B e
    constructor
    · intro f n h p v l a
      exact (manyMeasures t e (f n+1)).lifts f h l a
    · intro x h d
      exact Nat.lt_trans ((t.valid e).grows x h d) (k e.grows h d)
    intro x d f h a y l
    have z : span x d ≤ f y+1 := Nat.le_trans (limitVal h a l) (Nat.le_succ _)
    exact weaken h (upMeters t.advances e.grows h d z)
      ((manyMeasures t e (f y+1)).tracks h a) y l
  · intro U u f n h z p v l a
    exact Nat.lt_trans (t.fast u f h z l a) (Outruns.more (leap t) u f h z)
  intro B b x h d
  exact Nat.le_trans (t.cover b h d) (Nat.le_of_lt (k b h d))

def control81 : Rule := corridor
def meter81 : Meter := sweep
def control82 : Rule := amplify control81
def meter82 : Meter := reflect meter81

theorem sound81 : Sound control81 meter81 := passage
theorem sound82 : Sound control82 meter82 := faster sound81
theorem faster82 : Outruns control82 control81 := leap sound81
theorem taller82 : Taller meter82 meter81 := leapMeter sound81.advances

end Levels

end
end TreeColors
