import ColorArcDual

namespace TreeColors
noncomputable section
namespace Lattice

abbrev Pt := Int × Int
def det (a b : Pt) := a.1*b.2-a.2*b.1
def diff (a b : Pt) : Pt := (a.1-b.1,a.2-b.2)
def near (s : Nat) (a : Pt) :=
  a.1.natAbs ≤ s ∧ a.2.natAbs ≤ s

structure Frame (k s : Nat) where
  u : Pt
  v : Pt
  X : Nat → Pt
  Y : Nat → Pt
  basis : det u v ≠ 0
  start : diff (X 0) u = u
  fit : near s u ∧ near s v ∧ ∀ i, i ≤ k → near s (X i) ∧ near s (Y i)
  axis : ∀ i, i ≤ k → det (X i) u = 0 ∧ det (Y i) v = 0
  copy : ∀ i, i ≤ k → det (diff (Y i) (X i)) (diff v u) = 0
  cross : ∀ i, i < k → det (diff (X (i+1)) (Y i)) (diff (X i) v) = 0

def radius (k) := minimum (fun s => Nonempty (Frame k s))
def grid (n) := radius (Shifts.width n)
end Lattice

def seventyFourthEntry := Lattice.grid seventyThirdEntry

namespace Lattice

def scale (r : Nat) (a : Pt) : Pt := (r*a.1,r*a.2)

theorem intersect {a b x y : Pt} (h : det a b ≠ 0) (g : det x a = 0)
    (p : det y a = 0) (q : det (diff x y) b = 0) : x=y := by
  have x1 : (x.1-y.1)*det a b = det (diff x y) b*a.1 - det (diff x y) a*b.1 := by
    unfold det diff;dsimp;grind
  have x2 : (x.2-y.2)*det a b = det (diff x y) b*a.2 - det (diff x y) a*b.2 := by
    unfold det diff;dsimp;grind
  have e : det (diff x y) a = det x a - det y a := by unfold det diff;dsimp;grind
  rw [q,e,g,p] at x1 x2
  have m : (x.1-y.1)*det a b = 0 := by simpa using x1
  have n : (x.2-y.2)*det a b = 0 := by simpa using x2
  have := (Int.mul_eq_zero.mp m).resolve_right h
  have := (Int.mul_eq_zero.mp n).resolve_right h
  exact Prod.ext (by omega) (by omega)

theorem first {a b x : Pt} (h : det a b ≠ 0) (r s : Nat)
    (g : det x a = 0)
    (q : det (diff x (scale s b)) (diff (scale r a) b) = 0) :
    x = scale (r*s) a := by
  apply intersect (a:=a) (b:=diff (scale r a) b) _ g
  · unfold det scale;dsimp;grind
  · have e : det (diff x (scale (r*s) a)) (diff (scale r a) b) =
        det (diff x (scale s b)) (diff (scale r a) b) := by
      unfold det diff scale;dsimp;grind
    exact e.trans q
  · have u : det a (diff (scale r a) b) = -det a b := by
      unfold det diff scale;dsimp;grind
    omega

theorem second {a b y : Pt} (h : det a b ≠ 0) (r : Nat)
    (g : det y b = 0) (q : det (diff y (scale r a)) (diff b a) = 0) :
    y = scale r b := by
  apply intersect (a:=b) (b:=diff b a) _ g
  · unfold det scale;dsimp;grind
  · have e : det (diff y (scale r b)) (diff b a) =
        det (diff y (scale r a)) (diff b a) := by unfold det diff scale;dsimp;grind
    exact e.trans q
  · have u : det b (diff b a) = det a b := by unfold det diff;dsimp;grind
    omega

def span (i : Nat) := 2^(2^i)

theorem square (i) : span (i+1) = span i * span i := by
  unfold span
  rw [Nat.pow_succ 2 i,Nat.mul_two,Nat.pow_add]

theorem forced {k s} (D : Frame k s) {i} (l : i ≤ k) :
    D.X i = scale (span i) D.u ∧ D.Y i = scale (span i) D.v := by
  induction i with
  | zero =>
    have e := D.start
    have a : D.X 0 = scale (span 0) D.u := by
      have p := congrArg Prod.fst e
      have q := congrArg Prod.snd e
      simp [diff] at p q
      apply Prod.ext <;> simp [scale,span] <;> omega
    have c := D.copy 0 l
    rw [a] at c
    exact ⟨a,second D.basis _ (D.axis _ l).2 c⟩
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have c := D.cross i l
    rw [u,v] at c
    have a := first D.basis _ _ (D.axis _ l).1 c
    rw [← square] at a
    have t := D.copy _ l
    rw [a] at t
    exact ⟨a,second D.basis _ (D.axis _ l).2 t⟩

theorem required {k s} (D : Frame k s) : span k ≤ s := by
  have t := (D.fit.2.2 k (Nat.le_refl k)).1
  rw [(forced D (Nat.le_refl k)).1] at t
  simp only [near,scale,Int.natAbs_mul,Int.natAbs_natCast] at t
  by_cases h : D.u.1 = 0
  · have q : D.u.2 ≠ 0 := by
      intro e
      apply D.basis
      simp [det,h,e]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < D.u.2.natAbs)) t.2
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < D.u.1.natAbs)) t.1

def draw (k) : Frame k (span k) where
  u := (1,0)
  v := (0,1)
  X i := (span i,0)
  Y i := (0,span i)
  basis := by decide
  start := by decide
  fit := by
    have h : 0 < span k := Nat.two_pow_pos _
    refine ⟨by simp [near];omega,by simp [near];omega,?_⟩
    intro i l
    have a : span i ≤ span k := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) l)
    simp [near,a]
  axis := by intros;simp [det]
  copy := by intros;simp [det,diff]
  cross := by intro i _;rw [square];unfold det diff;dsimp;grind

theorem sharp (k) : radius k = 2^(2^k) := by
  have d : Nonempty (Frame k (span k)) := ⟨draw k⟩
  obtain ⟨⟨p⟩,z⟩ := minimumSpec (P:=fun s => Nonempty (Frame k s)) ⟨_,d⟩
  exact Nat.le_antisymm (z _ d) (required p)

theorem lower {n} (h : 256 ≤ n) :
    repeatOp PlotScale.unit (Signals.depth n) n < grid n := by
  have x := Shifts.lower h
  have y := Nat.lt_two_pow_self (n:=Shifts.width n)
  have z := Nat.lt_two_pow_self (n:=2^Shifts.width n)
  rw [grid,sharp]
  exact Nat.lt_trans x (Nat.lt_trans y z)
end Lattice

theorem seventyThirdLarge : 256 ≤ seventyThirdEntry :=
  Nat.le_trans seventySecondLarge (Nat.le_of_lt seventyThirdWins)

namespace PlotScale
theorem seventyFourthJump :
    repeatOp unit (Signals.depth seventyThirdEntry) seventyThirdEntry < seventyFourthEntry :=
  Lattice.lower seventyThirdLarge
end PlotScale

theorem seventyFourthWins : seventyThirdEntry < seventyFourthEntry := by
  have h := seventyThirdLarge
  have b : seventyThirdEntry ≤ Signals.depth seventyThirdEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth seventyThirdEntry))
    PlotScale.seventyFourthJump

end
end TreeColors
