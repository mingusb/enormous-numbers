import ColorDeletion

namespace TreeColors
noncomputable section
namespace Relative
open Desk

theorem eventuallyBeats {g f t} (e : Escapes g f) (u : Below t f) (p : Cmd) :
    ∃ b, ∀ n, b ≤ n → ∀ v, Solves t p n v → v < g n := by
  obtain ⟨r,w⟩ := u
  refine ⟨256+depth p+depth r,?_⟩
  intro n h v s
  exact e (by omega) (Nat.le_trans (overhead r p) (by omega)) (simulated w s)

theorem eventuallyExceeds {g f t} (e : Escapes g f) (u : Below t f) (p : Cmd) :
    ∃ b, ∀ n, b ≤ n → ∀ v, Solves t p n v →
      2^v < g n - n ∧ 2^v < g n / n := by
  obtain ⟨r,w⟩ := u
  refine ⟨256+depth p+depth r,?_⟩
  intro n h v s
  have c := overhead r p
  exact Escapes.record e (by omega : 256 ≤ n)
    (by omega : depth (compile r p) + 5 ≤ n) (simulated w s)

end Relative

namespace Levels
open Desk Summit Exchange

def source89 : Source := fun U f => Relative.full (source88 U f)

theorem recovers89 (U f x) : source89 U f (x*2*2*2*2*2) = f x := by
  rw [source89,Relative.four]
  have w (y) : source88 U f (y*2)=source87 U f y :=
    OwnCode.readWeave (OwnCode.stages _) 0 y
  rw [w,older87]
  exact base _ _ _

theorem expands89 : expands source89 := by
  intro U u f x h
  let d := raise Cmd.inc
  let q := Cmd.seq d (.seq d (.seq d (.seq d fetch)))
  let g := source89 U f
  have a : Solves g q x (g (x*2*2*2*2*2)) :=
    .seq (timesTwo _ _) (.seq (timesTwo _ _) (.seq (timesTwo _ _)
      (.seq (timesTwo _ _) (.seq (timesTwo _ _) .ask))))
  unfold g at a
  rw [recovers89] at a
  exact u _ h (Nat.le_trans (by decide : depth q ≤ 256) h) a

def growth89 := boost source89 growth88
def rate89 := liftGauge rate88
def engine89 := growth89 engine88
def gauge89 := rate89 gauge88
def control89 := engine89 control88
def meter89 := gauge89 meter88

theorem build89 : Builds growth89 rate89 := boostOK build88 expands89
theorem imp89 : Improves engine89 gauge89 := build89.gives imp88

theorem sound89 : Sound control89 meter89 := imp89.preserves sound88
theorem faster89 : Outruns control89 control88 := imp89.outruns sound88
theorem taller89 : Taller meter89 meter88 := imp89.taller sound88

theorem stronger89 {U} (u : Lift U) {f : Rate}
    (hf : ∀ n, 256 ≤ n → 0 < f n) :
    Escapes (control89 U f) (source89 U f) := by
  intro n h p v l s
  exact (train build88 imp88 sound88).overSource source89 u f h (hf n h) l s

end Levels

namespace Deletion
def run := Levels.control89 price OwnCode.run
end Deletion

namespace Summit
open Levels

def rank89 : Rate := fun x => meter89 one x (rank88 x)

theorem floor89 : Track rank89 Deletion.run :=
  track (sound89.valid (basic Deletion.strict)) floor88

theorem higher89 : Higher rank88 rank89 :=
  fun x h => Nat.lt_of_lt_of_le (sweepGain (basic Deletion.strict).grows h (rank88 x))
    (sound89.cover (basic Deletion.strict).grows h _)

theorem beyond89 {x} (h : 256 ≤ x) :
    ArrowRows.step (count rank88) x < rank89 x :=
  Nat.lt_of_lt_of_le (beyondValue (basic Deletion.strict).grows h (rank88 x))
    (sound89.cover (basic Deletion.strict).grows h _)

theorem escape89 : Desk.Escapes Deletion.run OwnCode.run := sound89.acts Deletion.strict _
end Summit

namespace Deletion
open Levels Desk

theorem resists : Escapes run (source89 price OwnCode.run) :=
  stronger89 strict fun n h =>
    Nat.zero_lt_of_lt (Summit.above h (Summit.floor88 n h) (Nat.le_refl n))

theorem marginForEveryPlan {d t} (w : Blueprints.Writes (source88 price OwnCode.run) d [] t)
    (p : Cmd) :
    ∃ b, ∀ n, b ≤ n → ∀ v,
      Solves (Relative.alongTree (source88 price OwnCode.run) t) p n v →
        2^v < run n - n ∧ 2^v < run n / n :=
  Relative.eventuallyExceeds resists (Relative.allPresented w).1 p
end Deletion

def eightyNinthEntry := Deletion.run eightyEighthEntry

theorem Altitude.stage89 : Altitude.Clears 12 Deletion.run :=
  Altitude.advance Altitude.stage88 (Summit.escape89)

namespace PlotScale
theorem eightyNinthJump :
    repeatOp unit (Summit.count Summit.rank89 eightyEighthEntry) eightyEighthEntry < eightyNinthEntry :=
  Summit.floor89 _ eightyEighthLarge _ (Nat.le_refl _)
end PlotScale

theorem eightyNinthWins : eightyEighthEntry < eightyNinthEntry :=
  Altitude.wins Altitude.stage89 eightyEighthLarge

theorem eightyNinthWider : Altitude.Wider eightySeventhEntry eightyEighthEntry eightyNinthEntry :=
  Altitude.wider Altitude.stage89 eightySeventhLarge eightyEighthWins

theorem eightyNinthLarge : 256 ≤ eightyNinthEntry :=
  Nat.le_trans eightyEighthLarge (Nat.le_of_lt eightyNinthWins)

end
end TreeColors
