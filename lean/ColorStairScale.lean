import ColorMaclagan

namespace TreeColors
noncomputable section
namespace Stair
open PlotScale

/-- Auxiliary lower bounds only. The record uses neither the hierarchy
nor the coding of vectors as lists. -/
def layer : Nat → Rate
  | 0 => unit
  | r+1 => fun n => repeatOp (layer r) n n

def height (n : Nat) := layer (n-4) n

theorem iterUp {f : Rate} (s : ∀ x, 4 ≤ x → x < f x) {x} (h : 4 ≤ x)
    (i : Nat) : x+i ≤ repeatOp f i x := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (s _ (by omega))

theorem grows (r n) (h : 4 ≤ n) : n < layer r n := by
  induction r generalizing n with
  | zero => exact rise h
  | succ r ih =>
    rw [layer]
    dsimp only
    have a := iterUp ih h n
    omega

theorem mono (r) : Calculus.Bounds (layer r) (layer r) := by
  induction r with
  | zero => exact fun _ _ h l => monotone h l
  | succ r ih =>
    intro x y h l
    exact Calculus.repeatBound ih (fun _ a => Nat.le_of_lt (grows r _ a)) h l l

theorem higher {r k n} (h : 4 ≤ n) (l : r ≤ k) :
    layer r n ≤ layer k n := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [layer]
    exact Nat.le_trans ih (Calculus.repeatBound (mono j)
      (fun _ a => Nat.le_of_lt (grows j _ a)) h (Nat.le_refl _) (by omega : 1 ≤ n))

theorem next {f : Rate} {r} (s : ∀ n, 4 ≤ n → layer r n < f n)
    {n} (h : 4 ≤ n) : layer (r+1) n < bank f n n - n := by
  have b (j : Nat) : repeatOp (layer r) j n ≤ bank f j n := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [nextBank,repeatOp]
      have w : 4 ≤ repeatOp (layer r) j n := Nat.le_trans (by omega) (iterUp (grows r) h j)
      exact Nat.le_trans (mono r _ _ w ih) (Nat.le_trans (Nat.le_of_lt
        (s _ (Nat.le_trans w ih))) (Nat.le_add_left ..))
  have e : 0 < n := by omega
  rw [layer]
  suffices ∀ i, 0 < i → repeatOp (layer r) i n < bank f i n - n from this n e
  rintro (_|i) a
  · omega
  rw [nextBank,repeatOp]
  have w : 4 ≤ repeatOp (layer r) i n := Nat.le_trans (by omega) (iterUp (grows r) h i)
  have v := Nat.lt_of_le_of_lt (mono r _ _ w (b i))
    (s _ (Nat.le_trans h (bankBase f i n)))
  have u := bankBase f i n
  omega

theorem dominate (r n) (h : 4 ≤ n) : layer r n < run (3+r) n := by
  induction r generalizing n with
  | zero => exact three h
  | succ r ih =>
    exact Nat.lt_of_lt_of_le (next ih h) (amplify _ _)

theorem lower {n} (h : 5 ≤ n) : repeatOp unit (height n) n < run n n := by
  let r := n-4
  have a : 4 ≤ n := by omega
  have b : n ≤ layer r n := Nat.le_of_lt (grows r n a)
  have c : repeatOp unit (height n) n ≤ layer 1 (layer r n) := iterMono a b _
  have d := higher (r:=1) (k:=r) (Nat.le_trans a b) (by unfold r; omega)
  have e : layer r (layer r n) ≤ layer (r+1) n :=
    Calculus.repeatBound (mono r) (fun _ u => Nat.le_of_lt (grows r _ u))
      a (Nat.le_refl n) (by omega : 2 ≤ n)
  have f := dominate (r+1) n a
  rw [show 3+(r+1) = n by unfold r; omega] at f
  exact Nat.lt_of_le_of_lt (Nat.le_trans c (Nat.le_trans d e)) f

end Stair

theorem twentyFirstLarge : 256 ≤ twentyFirstEntry :=
  Nat.le_trans twentiethLarge (Nat.le_of_lt twentyFirstWins)

namespace PlotScale
theorem twentySecondJump : repeatOp unit (Stair.height twentyFirstEntry) twentyFirstEntry < twentySecondEntry :=
  Stair.lower (Nat.le_trans (by decide : 5 ≤ 256) twentyFirstLarge)
end PlotScale

theorem twentySecondWins : twentyFirstEntry < twentySecondEntry := by
  have h : 4 ≤ twentyFirstEntry := Nat.le_trans (by decide) twentyFirstLarge
  have w := Stair.grows (twentyFirstEntry-4) _ h
  exact Nat.lt_trans (PlotScale.steps h (Nat.lt_trans (by omega : 0 < twentyFirstEntry) w))
    PlotScale.twentySecondJump


end
end TreeColors
