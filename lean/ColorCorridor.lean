import ColorTraffic

namespace TreeColors
noncomputable section
namespace Levels
open Summit ArrowRows Altitude

/-- Room zero and all further rooms through the incoming answer are used. -/
def corridor (U : Operator) (f : Rate) (n : Nat) :=
  repeatOp U (f n+1) f n

end Levels

namespace Ports
def run := Levels.corridor switchTime Breakup.run
end Ports

namespace Levels
open Summit ArrowRows Altitude

abbrev Index := Nat → Rate

def span (x d) := step (scale d) x + 1
def one : Index := fun _ d => d+1
def sweep (B : Index) : Index := fun x d => repeatOp (B x) (span x d) d

def Gaining (B : Index) := ∀ x, 256 ≤ x → ∀ d, d < B x d

structure Measures (U : Operator) (B : Index) : Prop where
  lifts : Lift U
  grows : Gaining B
  tracks : ∀ {x d f}, 256 ≤ x → At x d f → At x (B x d) (U f)

theorem basic {U} (e : Lift U) : Measures U one :=
  ⟨e,fun _ _ d => Nat.lt_succ_self d,fun h a => Summit.next h a (e _)⟩

theorem height {x} (h : 256 ≤ x) (d) : x+d ≤ scale d x := by
  induction d with
  | zero => exact Nat.le_of_lt ((regular 0).1 x (by omega))
  | succ d ih => exact Nat.lt_of_le_of_lt ih (scaleRises d h)

theorem spanBound {x} (h : 256 ≤ x) (d) : x+(x+d) < span x d := by
  have v := Stair.iterUp (Stair.grows 0) (by omega : 4 ≤ x) (scale d x)
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left (height h d) x) v)

theorem growsBy {P : Rate} (h : ∀ i, i < P i) (i j) :
    i + j ≤ repeatOp P j i := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.lt_of_le_of_lt ih (h _)

theorem sweepGain {B} (u : Gaining B) {x} (h : 256 ≤ x) (d) :
    2*d < sweep B x d := by
  have v := spanBound h d
  exact Nat.lt_of_lt_of_le (by omega : 2*d < d + span x d) (growsBy (u x h) d (span x d))

theorem beyondValue {B} (u : Gaining B) {x} (h : 256 ≤ x) (d) :
    step (scale d) x < sweep B x d :=
  Nat.le_trans (Nat.le_add_left (span x d) d) (growsBy (u x h) d (span x d))

theorem block {U B} (e : Measures U B) {x d f} (h : 256 ≤ x)
    (a : At x d f) (k : Nat) :
    At x (repeatOp (B x) k d) (repeatOp U k f) := by
  induction k with
  | zero => exact a
  | succ k ih => exact e.tracks h ih

theorem unfoldRoom {U B} (e : Measures U B) :
    Measures (corridor U) (sweep B) := by
  refine ⟨fun f => many (b:=fun i => f i+1) e.lifts (fun _ _ => Nat.succ_le_succ (Nat.zero_le _)),
    fun _ h d => Nat.lt_of_le_of_lt (by omega : d ≤ 2*d) (sweepGain e.grows h d),?_⟩
  intro x d f h a y l
  have z : span x d ≤ f y+1 := Nat.le_trans (limitVal h a l) (Nat.le_succ _)
  exact Nat.lt_of_lt_of_le (block e h a (span x d) y l) (climbing e.lifts (by omega) f z)

theorem track {U B} (e : Measures U B) {a f} (h : Track a f) :
    Track (fun x => B x (a x)) (U f) := fun _ s => e.tracks s (h _ s)

theorem forward {U B} (e : Measures U B) (a) :
    Higher a (fun x => sweep B x (a x)) := fun _ h => sweepGain e.grows h _

theorem first : Measures (corridor Ports.switchTime) (sweep one) :=
  unfoldRoom (basic Ports.strict)

end Levels

namespace Summit
open Levels

def rank81 : Rate := fun x => sweep one x (rank80 x)
theorem floor81 : Track rank81 Ports.run := track first floor80
theorem higher81 : Higher rank80 rank81 := forward (basic Ports.strict) _
theorem beyond81 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank80) x < rank81 x :=
  beyondValue (basic Ports.strict).grows h (rank80 x)
theorem escape81 : Desk.Escapes Ports.run Breakup.run := first.lifts _
end Summit

def eightyFirstEntry := Ports.run eightiethEntry

theorem Altitude.stage81 : Altitude.Clears 4 Ports.run :=
  Altitude.advance Altitude.stage80 (Summit.escape81)

namespace PlotScale
theorem eightyFirstJump :
    repeatOp unit (Summit.count Summit.rank81 eightiethEntry) eightiethEntry < eightyFirstEntry :=
  Summit.floor81 _ eightiethLarge _ (Nat.le_refl _)
end PlotScale

theorem eightyFirstWins : eightiethEntry < eightyFirstEntry :=
  Altitude.wins Altitude.stage81 eightiethLarge

theorem eightyFirstWider : Altitude.Wider seventyNinthEntry eightiethEntry eightyFirstEntry :=
  Altitude.wider Altitude.stage81 seventyNinthLarge eightiethWins

theorem eightyFirstLarge : 256 ≤ eightyFirstEntry :=
  Nat.le_trans eightiethLarge (Nat.le_of_lt eightyFirstWins)

end
end TreeColors
