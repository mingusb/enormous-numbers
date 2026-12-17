import ColorDice

namespace TreeColors
noncomputable section
namespace Dice

def shift (f : Weights) : Weights
  | 0 => 0
  | i+1 => f i
def grow (j : Nat) (f : Weights) : Weights :=
  fun i => shift f i - point j*f i
def poly : Nat → Weights
  | 0 => fun i => if i=0 then 1 else 0
  | j+1 => grow j (poly j)
def want : Rate
  | 0 => 1
  | j+1 => (1+2^(j+1))*want j

theorem top (r) : poly r r = 1 ∧ ∀ i, r < i → poly r i = 0 := by
  induction r with
  | zero => simp [poly];intro i h;omega
  | succ r ih =>
    rw [poly]
    constructor
    · rw [grow,shift,ih.1,ih.2 r.succ (by omega)];simp
    rintro (_|i) l
    · omega
    rw [grow,shift,ih.2 _ (by omega),ih.2 _ (by omega)]
    simp

theorem raised (f : Weights) (j k) :
    moment (shift f) j (k+1) = point j * moment f j k := by
  induction k with
  | zero => simp [moment,shift]
  | succ k ih =>
    rw [moment,ih,moment,points,shift,Int.mul_pow]
    simp only [point,Int.natCast_pow,Int.cast_ofNat_Int]
    grind

theorem product (r j) : moment (poly (r+1)) j (r+2) =
    (point j - point r) * moment (poly r) j (r+1) := by
  have e : moment (poly r) j (r+2) = moment (poly r) j (r+1) := by
    rw [moment,(top r).2 _ (by omega)]
    simp
  rw [poly]
  unfold grow
  rw [linear,raised,e]
  grind

theorem roots (r j) (h : j < r) : moment (poly r) j (r+1) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [product]
    by_cases b : j = r
    · simp [b]
    rw [ih (by omega),Int.mul_zero]

def alt (f : Weights) : Nat → Int
  | 0 => 0
  | i+1 => f i - alt f i

theorem triangle (f : Weights) (m) : (alt f m).natAbs ≤ faces f m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [alt,faces]
    exact Nat.le_trans (Int.natAbs_sub_le _ _) (by omega)

theorem moving (f : Weights) (m) : alt (shift f) (m+1) = alt f m ∧
    faces (shift f) (m+1) = faces f m := by
  induction m with
  | zero => simp [shift,alt,faces]
  | succ m ih => rw [alt,faces,shift,ih.1,ih.2];exact ⟨rfl,rfl⟩

theorem combined (g f : Weights) (a : Int) (m) :
    alt (fun i => g i - a*f i) m = alt g m - a*alt f m ∧
    faces (fun i => g i - a*f i) m ≤ faces g m + a.natAbs * faces f m := by
  induction m with
  | zero => simp [alt,faces]
  | succ m ih =>
    rw [alt,alt,alt,faces,faces,faces,ih.1,Nat.mul_add]
    constructor
    · grind
    have q := Int.natAbs_sub_le (g m) (a*f m)
    rw [Int.natAbs_mul] at q
    omega

theorem count (r) :
    alt (poly (r+1)) (r+2) = 2*(want r : Int) ∧ faces (poly (r+1)) (r+2) = 2*want r := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have p := combined (shift (poly (r+1))) (poly (r+1)) (point (r+1)) (r+3)
    obtain ⟨e,u⟩ := moving (poly (r+1)) (r+2)
    have v : alt (poly (r+1)) (r+3) = 0 - 2*(want r : Int) := by
      rw [alt,(top (r+1)).2 _ (by omega),ih.1]
    have y : faces (poly (r+1)) (r+3) = 2*want r := by
      rw [faces,(top (r+1)).2 _ (by omega),ih.2];simp
    rw [e,u,v,y,ih.1,ih.2] at p
    change alt (poly (r+2)) (r+3) = _ ∧ faces (poly (r+2)) (r+3) ≤ _ at p
    have c : alt (poly (r+2)) (r+3) = 2*(want (r+1) : Int) := by
      rw [p.1,want]
      simp only [point,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
      grind
    refine ⟨c,Nat.le_antisymm (Nat.le_trans p.2 ?_) ?_⟩
    · rw [point,Int.natAbs_natCast,want]
      grind
    have q := triangle (poly (r+2)) (r+3)
    rw [c,Int.natAbs_mul,Int.natAbs_natCast] at q
    exact q

theorem oneDim {d f} (p : equal d f) (i) (u : i < d+2) :
    f i = f (d+1)*poly (d+1) i := by
  let c := f (d+1)
  let g : Weights := fun j => f j - c * poly (d+1) j
  have topZero : g (d+1) = 0 := by simp [g,c,(top _).1]
  have h (j) (l : j < d+1) : moment g j (d+1) = 0 := by
    have q : moment g j (d+2) = 0 := by
      unfold g
      rw [linear,p j (by omega),roots _ _ l]
      simp
    rw [moment,topZero] at q
    simpa using q
  have w : g i = 0 := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with l|l
    · exact nonsingular _ _ h _ l
    exact l.symm ▸ topZero
  exact Int.sub_eq_zero.mp w

theorem multiples {d f} (p : equal d f) :
    faces f (d+2) = (f (d+1)).natAbs * (2*want d) := by
  suffices ∀ m, m ≤ d+2 → faces f m = (f (d+1)).natAbs * faces (poly (d+1)) m by
    rw [this (d+2) (Nat.le_refl _),(count _).2]
  intro m h
  induction m with
  | zero => simp [faces]
  | succ m ih =>
    rw [faces,faces,ih (by omega),oneDim p m h,Int.natAbs_mul,Nat.mul_add]

theorem positive (d) : 0 < want d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) ih

theorem best (d) : least d = want d := by
  have w : possible d (want d) := ⟨poly (d+1),fun j h => roots _ j (by omega),positive d,(count d).2⟩
  obtain ⟨⟨f,u,v,q⟩,z⟩ := minimumSpec (P:=possible d) ⟨_,w⟩
  rw [multiples u] at q
  have r : 0 < (f (d+1)).natAbs := by
    by_cases h : (f (d+1)).natAbs=0
    · rw [h,Nat.zero_mul] at q;omega
    omega
  have t := Nat.le_mul_of_pos_left (2*want d) r
  unfold least
  exact Nat.le_antisymm (z _ w) (by omega)

theorem size (d) : 2^d ≤ want d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d _ =>
    rw [want]
    exact Nat.le_trans (Nat.le_add_left _ 1) (Nat.le_mul_of_pos_right _ (positive _))

theorem lower {n} (h : 64 ≤ n) :
    repeatOp PlotScale.unit (Machine.best n) n < cost n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have q := Dial.span h
  have a := PlotScale.iterMono (by omega : 4 ≤ n) (Nat.le_of_lt g) (Machine.best n)
  rw [cost,best]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : _ < Suite.horizon n)
    (Nat.le_of_lt Nat.lt_two_pow_self)) (size _)

end Dice

theorem sixtiethLarge : 256 ≤ sixtiethEntry :=
  Nat.le_trans fiftyNinthLarge (Nat.le_of_lt sixtiethWins)

namespace PlotScale
theorem sixtyFirstJump :
    repeatOp unit (Machine.best sixtiethEntry) sixtiethEntry < sixtyFirstEntry :=
  Dice.lower (Nat.le_trans (by decide) sixtiethLarge)
end PlotScale

theorem sixtyFirstWins : sixtiethEntry < sixtyFirstEntry := by
  have h := sixtiethLarge
  have b : sixtiethEntry < Machine.best sixtiethEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < sixtiethEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best sixtiethEntry))
    PlotScale.sixtyFirstJump

end
end TreeColors
