import ColorPasture

/-! At a limit, the actual computation picks an index using the incoming
oracle. The comparison picks an index using only its certified lower bound. -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk

def along (a : Nat → Rule) : Rule := fun U f n => a (f n+1) U f n
def traceAt (b : Nat → Meter) : Meter := fun B x d => b (span x d) B x d

structure Chain (a : Nat → Rule) (b : Nat → Meter) : Prop where
  works : ∀ i, Sound (a i) (b i)
  rises : ∀ i, Outruns (a (i+1)) (a i)
  raises : ∀ i, Taller (b (i+1)) (b i)

variable {a : Nat → Rule} {b : Nat → Meter}

theorem Chain.ascend (e : Chain a b) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (z : 0 < f n) {i j} (s : i ≤ j) :
    a i U f n ≤ a j U f n := by
  induction s with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (Outruns.more (e.rises k) u f h z))

theorem Chain.higher (e : Chain a b) {B} (u : Gaining B) {x}
    (h : 256 ≤ x) (d) {i j} (s : i ≤ j) :
    b i B x d ≤ b j B x d := by
  induction s with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (e.raises k u h d))

theorem Chain.atIndex (e : Chain a b) {U} (u : Lift U) (f) {n}
    (h : 256 ≤ n) (z : 0 < f n) {i} (s : i ≤ f n)
    {p v} (w : depth p ≤ n) (r : Solves (a i U f) p n v) :
    v < along a U f n :=
  Nat.lt_of_lt_of_le (e.rises i u f h z w r)
    (e.ascend u f h z (Nat.succ_le_succ s))

theorem Chain.past (e : Chain a b) : Outruns (along a) (a 0) := by
  intro U u f n h z p v w r
  exact e.atIndex u f h z (Nat.zero_le _) w r

theorem Chain.higherIndex (e : Chain a b) {B} (u : Gaining B) {x}
    (h : 256 ≤ x) (d) {i} (q : i < span x d) :
    b i B x d < traceAt b B x d :=
  Nat.lt_of_lt_of_le (e.raises i u h d) (e.higher u h d q)

theorem Chain.higherZero (e : Chain a b) : Taller (traceAt b) (b 0) := by
  intro B u x h d
  exact e.higherIndex u h d (Nat.succ_pos _)

theorem Chain.sound (e : Chain a b) : Sound (along a) (traceAt b) := by
  constructor
  · intro U B q
    constructor
    · intro f n h p v w s
      exact ((e.works (f n+1)).valid q).lifts f h w s
    · intro x h d
      exact ((e.works (span x d)).valid q).grows _ h _
    intro x d f h t y l
    have v : span x d ≤ f y+1 := Nat.le_trans (limitVal h t l) (Nat.le_succ _)
    exact weaken h (e.higher q.grows h d v)
      (((e.works (f y+1)).valid q).tracks h t) y l
  · intro U u f n h z p v w r
    exact (e.works (f n+1)).fast u f h z w r
  intro B u x h d
  exact (e.works (span x d)).cover u h d

abbrev Engine := Rule → Rule
abbrev Gauge := Meter → Meter

structure Improves (X : Engine) (Y : Gauge) : Prop where
  preserves : ∀ {T P}, Sound T P → Sound (X T) (Y P)
  outruns : ∀ {T P}, Sound T P → Outruns (X T) T
  taller : ∀ {T P}, Sound T P → Taller (Y P) P

theorem initial : Improves amplify reflect :=
  ⟨fun t => faster t,fun t => leap t,fun t => leapMeter t.advances⟩

variable {X : Engine} {Y : Gauge} {T : Rule} {P : Meter}

def climb (X : Engine) : Engine := fun T => along (fun k => repeatOp X k T)
def gauge (Y : Gauge) : Gauge := fun P => traceAt (fun k => repeatOp Y k P)

theorem Improves.series (e : Improves X Y) (t : Sound T P) :
    Chain (fun k => repeatOp X k T) (fun k => repeatOp Y k P) := by
  have l (k) : Sound (repeatOp X k T) (repeatOp Y k P) := by
    induction k with
    | zero => exact t
    | succ k ih => exact e.preserves ih
  exact ⟨l,fun k => e.outruns (l k),fun k => e.taller (l k)⟩

theorem Improves.climb (e : Improves X Y) : Improves (climb X) (gauge Y) :=
  ⟨fun t => (e.series t).sound,fun t => (e.series t).past,
    fun t => (e.series t).higherZero⟩

def engine83 := climb amplify
def gauge83 := gauge reflect
def control83 := engine83 control82
def meter83 := gauge83 meter82

theorem imp83 : Improves engine83 gauge83 := initial.climb
theorem sound83 : Sound control83 meter83 := imp83.preserves sound82
theorem faster83 : Outruns control83 control82 := imp83.outruns sound82
theorem taller83 : Taller meter83 meter82 := imp83.taller sound82

theorem allDepths83 {U} (u : Lift U) (f) {n} (h : 256 ≤ n) (z : n ≤ f n)
    {i} (s : i ≤ n) {p v} (w : depth p ≤ n)
    (r : Solves (repeatOp amplify i control82 U f) p n v) :
    v < control83 U f n :=
  (initial.series sound82).atIndex u f h (by omega) (Nat.le_trans s z) w r

end Levels

end
end TreeColors
