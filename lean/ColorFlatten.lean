import ColorSpectrum

namespace TreeColors
noncomputable section
namespace Wave

structure Level (m k : Nat) (E : Seq) (T : Int) : Prop where
  real : mix m E
  pos : 0 < T
  off : E m = 0
  upper : ∀ i, i < m → loss E i ≤ T
  slope : ∀ i, i < k → loss E i ≤ loss E (i+1)
  exactAt : ∀ i, k ≤ i → i < m → loss E i = T

variable {m k : Nat} {E : Seq} {T : Int}

def blend (D g : Int) (E F : Seq) : Seq := fun i => D*E i + g*F i
theorem spec (D g E F i) :
    loss (blend D g E F) i = D*loss E i + g*loss F i := by
  simp only [loss,blend]
  grind

theorem added {D g E F} (p : 0 ≤ D) (q : 0 ≤ g) (a : mix m E) (b : mix m F) :
    mix m (blend D g E F) := by
  have h := mix.add (mix.times D.toNat a) (mix.times g.toNat b)
  unfold blend
  simpa only [Int.toNat_of_nonneg p,Int.toNat_of_nonneg q] using h

theorem flatten (h : k < m) (a : Level m (k+1) E T) :
    ∃ F U, Level m k F U := by
  let s := signal m k
  let D := loss s k
  let g := T-loss E k
  have p : 0 < D := positive (Nat.le_of_lt h)
  have t := a.upper k h
  have q : 0 ≤ g := by unfold g;omega
  let B := blend D g E s
  have peak : loss B k = D*T := by
    unfold B
    rw [spec]
    change D*loss E k+g*D = _
    unfold g
    grind
  have slope (i) (u : i < k) : loss B i ≤ loss B (i+1) := by
    unfold B
    rw [spec,spec]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (a.slope _ (by omega)) (by omega))
      (Int.mul_le_mul_of_nonneg_left (rising (Nat.le_of_lt h) u) q)
  have flat (i) (u : k ≤ i) (v : i < m) : loss B i = D*T := by
    rcases Nat.lt_or_eq_of_le u with d|d
    · unfold B
      have z : loss s i = 0 := by
        rw [loss];unfold s;rw [dead _ d,dead _ (show k < i+1 by omega)];omega
      rw [spec,a.exactAt i d v,z,Int.mul_zero,Int.add_zero]
    rwa [← d]
  have mono (i j) (b : i ≤ j) (l : j ≤ k) : loss B i ≤ loss B j := by
    induction b with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans (ih (by omega)) (slope _ (by omega))
  refine ⟨B,D*T,added (by omega) q a.real (allowed _ _),Int.mul_pos p a.pos,?_,?_,slope,flat⟩
  · change D*E m + g*signal m k m = 0
    rw [a.off,dead _ h];simp
  intro i d
  rcases Nat.le_total i k with z|z
  · exact Int.le_trans (mono _ _ z (Nat.le_refl _)) (Int.le_of_eq peak)
  exact Int.le_of_eq (flat _ z d)

theorem uniform (m) : ∃ E T, Level m 0 E T := by
  have h (j : Nat) (u : j ≤ m) : ∃ E T, Level m (m-j) E T := by
    induction j with
    | zero =>
      exact ⟨_,1,.empty,by decide,rfl,fun _ _ => by simp [loss],
        fun _ _ => Int.le_refl _,fun _ q p => False.elim (by omega)⟩
    | succ j ih =>
      obtain ⟨E,T,a⟩ := ih (by omega)
      rw [show m-j = m-(j+1)+1 by omega] at a
      exact flatten (by omega) a
  simpa using h m (Nat.le_refl m)

theorem neverRise (h : mix m E) (j) (l : j ≤ m) : E (j+1) ≤ E j := by
  induction h with
  | empty => exact Int.le_refl _
  | add _ _ a b => exact Int.add_le_add a b
  | times _ _ a => exact Int.mul_le_mul_of_nonneg_left a (Int.natCast_nonneg _)
  | @one p f s v =>
    unfold meter
    rw [show m+1-j = m-j+1 by omega,show m+1-(j+1) = m-j by omega,
      Nat.pow_succ,Nat.mul_comm (2^j),Int.pow_succ,Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left (decreases v _) (Int.pow_nonneg (by decide))

theorem exactDrop (h : Level m 0 E T) : E 0 = m*T := by
  have q (j) (p : j ≤ m) : E 0 = j*T + E j := by
    induction j with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      have r := h.exactAt i (Nat.zero_le _) p
      rw [loss] at r
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  simpa [h.off] using q m (Nat.le_refl _)

theorem necessary (p : 0 < m) {b} (h : enough m b) : 2^(m+1) ≤ b := by
  obtain ⟨E,T,z⟩ := uniform m
  have y := exactDrop z
  have g : 0 < E 0 := by rw [y];exact Int.mul_pos (by omega) z.pos
  obtain ⟨j,d,w,q⟩ := h _ z.real g
  by_cases a : j < m
  · rw [z.exactAt j (Nat.zero_le _) a,y] at q
    exact False.elim (Int.lt_irrefl _ q)
  rwa [show m=j by omega]

theorem sharp (p : 0 < m) : required m = 2^(m+1) := by
  have r := minimumSpec (P:=enough m) ⟨_,upper m⟩
  exact Nat.le_antisymm (r.2 _ (upper m)) (necessary p r.1)

theorem lower {n} (h : 256 ≤ n) : repeatOp PlotScale.unit (Signals.depth n) n < cost n := by
  have u := Signals.lower h
  rw [cost,sharp (by omega)]
  exact Nat.lt_trans u (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
end Wave

theorem sixtyEighthLarge : 256 ≤ sixtyEighthEntry :=
  Nat.le_trans sixtySeventhLarge (Nat.le_of_lt sixtyEighthWins)

namespace PlotScale
theorem sixtyNinthJump :
    repeatOp unit (Signals.depth sixtyEighthEntry) sixtyEighthEntry < sixtyNinthEntry :=
  Wave.lower sixtyEighthLarge
end PlotScale

theorem sixtyNinthWins : sixtyEighthEntry < sixtyNinthEntry := by
  have h := sixtyEighthLarge
  have b : sixtyEighthEntry ≤ Signals.depth sixtyEighthEntry := Signals.enough h _
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Signals.depth sixtyEighthEntry))
    PlotScale.sixtyNinthJump

end
end TreeColors
