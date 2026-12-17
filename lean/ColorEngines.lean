import ColorEnclosure

/-! Sums indexed by any well-founded countably branching tree. Each
child changes how all subsequent children act on the incoming engine. -/
namespace TreeColors
noncomputable section
namespace Levels
open Summit Desk

abbrev Maker := Engine → Engine
abbrev ScaleMaker := Gauge → Gauge

structure Builds (F : Maker) (G : ScaleMaker) : Prop where
  gives : ∀ {X Y}, Improves X Y → Improves (F X) (G Y)
  further : ∀ {X Y T P}, Improves X Y → Sound T P → Outruns (F X T) (X T)
  above : ∀ {X Y T P}, Improves X Y → Sound T P → Taller (G Y P) (Y P)

theorem baseMaker : Builds climb gauge := by
  refine ⟨fun e => e.climb,?_,?_⟩
  · intro X Y T P e t U u f n h j p v l a
    exact (e.series t).atIndex u f h j (i:=1) j l a
  intro X Y T P e t B b x h d
  have k := spanBound h d
  exact (e.series t).higherIndex b h d (i:=1) (by omega)

def traverse {A : Type} (c : Nat → A → A) : Nat → A → A
  | 0, X => X
  | k+1, X => c k (traverse c k X)

def combine (c : Nat → Maker) : Maker :=
  fun X T => along (fun i => traverse c i X T)
def combineGauge (b : Nat → ScaleMaker) : ScaleMaker :=
  fun Y P => traceAt (fun i => traverse b i Y P)

variable {c : Nat → Maker} {b : Nat → ScaleMaker}
variable {X : Engine} {Y : Gauge} {T : Rule} {P : Meter}

theorem pieces (w : ∀ i, Builds (c i) (b i)) (e : Improves X Y) (k) :
    Improves (traverse c k X) (traverse b k Y) := by
  induction k with
  | zero => exact e
  | succ k ih => exact (w k).gives ih

theorem partialChain (w : ∀ i, Builds (c i) (b i)) (e : Improves X Y)
    (t : Sound T P) :
    Chain (fun i => traverse c i X T) (fun i => traverse b i Y P) :=
  ⟨fun i => (pieces w e i).preserves t,
   fun i => (w i).further (pieces w e i) t,
   fun i => (w i).above (pieces w e i) t⟩

theorem combineOK (w : ∀ i, Builds (c i) (b i)) :
    Builds (combine c) (combineGauge b) := by
  constructor
  · intro X Y e
    constructor
    · intro T P t
      exact (partialChain w e t).sound
    · intro T P t U u f n h j p v l a
      exact (pieces w e (f n+1)).outruns t u f h j l a
    intro T P t B u x h d
    exact (pieces w e (span x d)).taller t u h d
  · intro X Y T P e t
    exact (partialChain w e t).past
  intro X Y T P e t
  exact (partialChain w e t).higherZero

inductive Plan where
  | bud
  | fan (child : Nat → Plan)

def Plan.act : Plan → Maker
  | .bud => climb
  | .fan a => combine (fun i => (a i).act)

def Plan.read : Plan → ScaleMaker
  | .bud => gauge
  | .fan a => combineGauge (fun i => (a i).read)

theorem Plan.builds (p : Plan) : Builds p.act p.read := by
  induction p with
  | bud => exact baseMaker
  | fan a ih => exact combineOK ih

def uniform : Nat → Plan
  | 0 => .bud
  | k+1 => .fan (fun _ => uniform k)

def canopy : Plan := .fan uniform

def engine84 := canopy.act engine83
def gauge84 := canopy.read gauge83
def control84 := engine84 control83
def meter84 := gauge84 meter83
theorem imp84 : Improves engine84 gauge84 := canopy.builds.gives imp83
theorem sound84 : Sound control84 meter84 := imp84.preserves sound83
theorem faster84 : Outruns control84 control83 := imp84.outruns sound83
theorem taller84 : Taller meter84 meter83 := imp84.taller sound83

def shorter84 (i : Nat) := traverse (fun j => (uniform j).act) i engine83 control83

theorem everyPrefix84 {U} (u : Lift U) (f) {n} (h : 256 ≤ n) (z : n ≤ f n)
    {i} (s : i ≤ n) {p v} (w : depth p ≤ n)
    (r : Solves (shorter84 i U f) p n v) :
    v < control84 U f n :=
  (partialChain (fun j => (uniform j).builds) imp83 sound83).atIndex
    u f h (by omega) (Nat.le_trans s z) w r
end Levels

end
end TreeColors
