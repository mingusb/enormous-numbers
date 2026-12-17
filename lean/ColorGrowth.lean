import ColorFrontLimit

namespace TreeColors
noncomputable section
namespace Front
open PlotScale

def Prices (n : Nat) (f : Rate) (t : Reader) (a : Rate) :=
  ∀ x i, 4 ≤ x → x ≤ n+i → x < a x ∧ a x ≤ n+reach t f i

theorem tally {n f t a} (h : Prices n f t a) {x i j k}
    (u : 4 ≤ x) (e : x ≤ n+i) (p : k ≤ j) :
    repeatOp a k x ≤ n + reach (many t j) f i := by
  have b (r) : 4 ≤ repeatOp a r x ∧ repeatOp a r x ≤ n + reach (many t r) f i := by
    induction r with
    | zero => exact ⟨u,e⟩
    | succ r ih =>
      rw [many,chain,repeatOp]
      obtain ⟨s,q⟩ := h _ _ ih.1 ih.2
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt s),q⟩
  induction p with
  | refl => exact (b k).2
  | step _ ih =>
    rw [many,chain]
    exact Nat.le_trans ih (Nat.add_le_add_left (later _ _ _) _)

theorem budget {n f} (l : Increases f) (s : n ≤ f 0) (i : Nat) : n+i ≤ f i :=
  Nat.le_trans (Nat.add_le_add_right s i) (order l i)

theorem finiteLevels {n f} (l : Increases f) (s : n ≤ f 0) (d : Nat) :
    Prices n f (repeatOp grow d one) (Vectors.finish d) := by
  induction d with
  | zero => exact fun _ _ _ e => ⟨Nat.lt_succ_self _,Nat.succ_le_succ e⟩
  | succ d ih =>
    intro x i u e
    have m := budget l s i
    refine ⟨Vectors.further _ _,?_⟩
    rw [Vectors.finish,repeatOp,grow,reach]
    exact tally ih u (by omega) (by omega)

theorem first {n f} (l : Increases f) (s : n ≤ f 0) :
    Prices n f (diag one) unit := by
  intro x i u e
  have m := budget l s i
  refine ⟨rise u,?_⟩
  rw [diag,reach]
  have q := (finiteLevels l s (f i) x (i+1) u (by omega)).2
  have v := Vectors.scale u (x-2) (f i-x) x x (Nat.le_refl _) (Nat.le_refl _)
  rw [show f i-x+(x-2)+2 = f i by omega] at v
  exact Nat.le_trans v q

theorem more {n f} (l : Increases f) (s : n ≤ f 0) (d : Nat) :
    Prices n f (repeatOp grow d (diag one)) (Stair.layer d) := by
  induction d with
  | zero => exact first l s
  | succ d ih =>
    intro x i u e
    have m := budget l s i
    refine ⟨Stair.grows _ _ u,?_⟩
    rw [Stair.layer,repeatOp,grow,reach]
    exact tally ih u (by omega) (by omega)

def speed (x : Nat) := Stair.layer x x


theorem second {n f} (l : Increases f) (s : n ≤ f 0) :
    Prices n f block speed := by
  intro x i u e
  have m := budget l s i
  refine ⟨Stair.grows _ _ u,?_⟩
  rw [block,diag,reach]
  exact Nat.le_trans (Stair.higher u (by omega : x ≤ f i))
    (more l s (f i) x (i+1) u (by omega)).2
theorem largeStep {t} (h : 4 ≤ t) : t+t ≤ speed t := by
  have u : Stair.layer 1 t ≤ speed t := Stair.higher h (by omega : 1 ≤ t)
  exact Nat.le_trans (Stair.iterUp (f:=unit) (fun _ a => rise a) h t) u


def cut (n j : Nat) := repeatOp (repeatOp speed n) j n
def gain (n : Nat) := cut n n
def tint (n x : Nat) := peak (fun j => j < n ∧ cut n j ≤ max n x)
def dye (n : Nat) : Ramsey.Paint := fun w => tint n (w.getD 0 0)

theorem cutUp {n} (h : 4 ≤ n) (j) : n ≤ cut n j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have t := Stair.iterUp (f:=speed) (fun x a => Stair.grows x x a)
      (Nat.le_trans h ih) n
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ n) t)

theorem chosen {n} (h : 4 ≤ n) (x) :
    Peak (fun j => j < n ∧ cut n j ≤ max n x) (tint n x) :=
  hasPeak (b:=n) (fun _ t => Nat.le_of_lt t.1) ⟨0,by omega,Nat.le_max_left _ _⟩

theorem colorAt (n) (x) : dye n (sample block x) = tint n (x 0) := by
  unfold dye sample
  rw [KeySet.atIndex _ (reads _ _)]

def pivot (n) (f : Rate) := reach (many block n) f 0
def jump (n) (f : Rate) := fun i => pivot n f + i

theorem compare {n f} {c} (h0 : 4 ≤ n) (h : ∀ g, Increases g →
    g (reach block (f ∘ g) 0 - 1) < length n f → dye n (sample block (f ∘ g)) = c) :
    tint n (f 0) = tint n (f (pivot n f)) := by
  have e : length n f = reach block f (reach block f (pivot n f)) := by
    unfold length
    rw [many,chain,many,chain]
    rfl
  have z := reads f (pivot n f)
  have v := reads f (reach block f (pivot n f))
  have u : reach block f 0 ≤ pivot n f ∨ n = 0 := by
    cases n with
    | zero => exact .inr rfl
    | succ n =>
      left
      unfold pivot
      rw [iter,Vectors.turn]
      have t := later (many block n) f (reach block f 0)
      rwa [iter] at t
  have w : reach block f 0 - 1 < length n f := by
    rcases u with t|t
    · omega
    omega
  have a := h id Ramsey.increasingId w
  have m : pivot n f + reach block (f ∘ jump n f) 0 = reach block f (pivot n f) :=
    (slide block f (pivot n f) 0).symm
  have b := h (jump n f) (fun _ _ l => Nat.add_lt_add_left l _)
    (by change pivot n f + _ < _;omega)
  rw [colorAt] at a b
  exact a.trans b.symm

theorem high {n f} (h : 4 ≤ n) (l : Increases f) (s : n ≤ f 0)
    (p : tint n (f 0) = tint n (f (pivot n f))) :
    gain n ≤ f 0 + pivot n f := by
  let c := tint n (f 0)
  have x : c < n ∧ cut n c ≤ max n (f 0) := (chosen h _).1
  have q := cutUp h c
  have d : cut n (c+1) ≤ f 0 + pivot n f :=
    tally (second l (Nat.le_refl _)) (Nat.le_trans h q) (i:=0) (by change cut n c ≤ f 0 + 0;omega) (Nat.le_refl n)
  have r := order l (pivot n f)
  have last : c+1 = n := by
    by_cases a : c+1 < n
    · have w : c+1 ≤ c := Nat.le_trans
        ((chosen h (f (pivot n f))).2 _ ⟨a,by omega⟩) (Nat.le_of_eq p.symm)
      omega
    omega
  rw [last] at d
  exact d

theorem gainFormula (n) : gain n = repeatOp speed (n*n) n := by
  unfold gain cut
  rw [repeatMul]

theorem lower {n} (h : 4 ≤ n) : repeatOp unit (gain n) n < run n := by
  apply (exactRun (by omega : 0 < n)).2
  refine ⟨dye n,fun _ => (chosen h _).1.1,?_⟩
  rintro ⟨f,l,s,b,c,g⟩
  have t : n ≤ gain n := cutUp h n
  have v : 4 ≤ gain n := by omega
  have a : repeatOp unit (gain n) n ≤ speed (gain n) :=
    Nat.le_trans (iterMono h t _)
      (Stair.higher (r:=1) v (by omega : 1 ≤ gain n))
  have u := largeStep v
  have w := largeStep (by omega : 4 ≤ speed (gain n))
  have p := high h l s (compare h g)
  have y : speed (speed (gain n)) ≤ f 0 + length n f := by
    unfold length
    rw [many,chain,many,chain]
    have z := second l (Nat.le_refl _) _ _ v p
    exact (second l (Nat.le_refl _) _ _ (Nat.le_trans v (Nat.le_of_lt z.1)) z.2).2
  have q := order l (length n f - 1)
  omega

end Front


theorem twentySeventhLarge : 256 ≤ twentySeventhEntry :=
  Nat.le_trans twentySixthLarge (Nat.le_of_lt twentySeventhWins)

namespace PlotScale
theorem twentyEighthJump : repeatOp unit (Front.gain twentySeventhEntry) twentySeventhEntry < twentyEighthEntry :=
  Front.lower (Nat.le_trans (by decide : 4 ≤ 256) twentySeventhLarge)
end PlotScale

theorem twentyEighthWins : twentySeventhEntry < twentyEighthEntry := by
  have h : 4 ≤ twentySeventhEntry := Nat.le_trans (by decide) twentySeventhLarge
  have s : twentySeventhEntry ≤ Front.gain twentySeventhEntry := Front.cutUp h twentySeventhEntry
  exact Nat.lt_trans (PlotScale.steps h (by omega : 0 < Front.gain twentySeventhEntry))
    PlotScale.twentyEighthJump


end
end TreeColors
