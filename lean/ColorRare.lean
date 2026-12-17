import ColorSuite

/-! One rare prefix imposes a lower bound on all simultaneous tests. -/
namespace TreeColors
open Classical
noncomputable section
namespace Suite
open Query Scan Machine Lot

theorem splitCount (D : List Tape) (f : Tape → Bool) :
    tally D (fun x => f x = true) + tally D (fun x => f x = false) = D.length := by
  induction D with
  | nil => rfl
  | cons x l ih =>
    unfold tally at *
    rw [sumStep,sumStep,List.length_cons]
    cases h : f x <;> simp [h] at ih ⊢ <;> omega

theorem advance (k i : Nat) (x : Tape) (b) :
    seen (front b x) (i+1) k = seen x i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [seen,seen,ih]; rfl

theorem tallyDouble {A : Type} (l r : List A) (p : A → Prop) :
    tally (l++r) p = tally l p + tally r p := by
  simp [tally,sum]

theorem tallyMap {A B : Type} (l : List A) (f : A → B) (p : B → Prop) :
    tally (l.map f) p = tally l (fun i => p (f i)) := by
  simp [tally,sum,Function.comp_def]

theorem impossible {A : Type} (l : List A) : tally l (fun _ => False) = 0 := by
  unfold tally
  induction l with
  | nil => rfl
  | cons x l ih => rw [sumStep,ih]; simp

theorem rare {k m : Nat} (h : m ≤ k) :
    tally (inputs k) (fun x => seen x 0 m = false) = 2^(k-m) := by
  induction m generalizing k with
  | zero =>
    simpa only [seen,Nat.sub_zero] using (total (inputs k)).trans (length k)
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [inputs,tallyDouble,tallyMap,tallyMap]
      have left : (fun x => seen (front false x) 0 (m+1) = false) =
          (fun x => seen x 0 m = false) := by
        funext x
        rw [seen,advance m 0]
        rfl
      have right : (fun x => seen (front true x) 0 (m+1) = false) =
          (fun _ : Tape => False) := by
        funext x
        simp [seen,front]
      rw [left,right,impossible,ih (by omega),Nat.add_zero,Nat.succ_sub_succ]

theorem yes {n} (h : 3 ≤ n) : Allowed n (fun _ => true) := by
  let b : Box := ⟨.zero,.zero,.zero,.inc .zero⟩
  exact ⟨b,⟨Nat.le_trans (by decide : 2 ≤ 3) h,h⟩,0,.lit,fun _ => .on (.up .lit)⟩

theorem need {n w} (h : 3 ≤ n) (f : Allowed n (fun x => seen x 0 w)) :
    2^w ≤ 2*needed n := by
  let D := inputs (horizon n)
  let P := fun x => seen x 0 w = true
  have le : w ≤ horizon n :=
    (optimalOR w).2 _ ⟨_,tableOK (universal n _ f),tableHeight _ _⟩
  have hit : mass D (needed n) (fun l => ∀ x ∈ l, P x) ≤ mass D (needed n) (Bad n) := by
    apply Lot.mono
    intro l e
    exact ⟨_,_,f,yes h,fun r => by have := congrFun r Blank; simp [onBlank] at this,e⟩
  rw [product] at hit
  let z := 2^(horizon n - w)
  have q : tally D P + z = D.length := by
    unfold z D P
    rw [← rare le]
    exact splitCount _ _
  have p : D.length = 2^w * z := by
    unfold D z
    rw [length,← Nat.pow_add,Nat.add_sub_of_le le]
  have t : 0 < D.length := by unfold D; rw [length]; exact Nat.pow_pos (by decide)
  have j := required t q (Nat.le_trans (Nat.mul_le_mul_left 2 hit) (success n).1)
  rw [p] at j
  exact Nat.le_of_mul_le_mul_right j (Nat.pow_pos (by decide))

theorem lower {n} (h : 64 ≤ n) :
    let s := Machine.best n
    2^(repeatOp PlotScale.unit s s + 1) ≤ needed n := by
  have p : 2 ≤ n := by omega
  obtain ⟨a,b,x,e⟩ := (bestSpec p).1
  have t : n < Machine.best n :=
    exceed (p:=.zero) (e:=.x) (show 1+1 < n by omega) .vx
  have y := need (by omega : 3 ≤ n)
    ⟨device a b,⟨x,Nat.le_trans overhead h⟩,window (by omega) e⟩
  rw [Nat.pow_succ,Nat.mul_comm 2 (needed n)] at y
  exact Nat.le_of_mul_le_mul_right y (by decide : 0 < 2)

end Suite

theorem eighteenthLarge : 256 ≤ eighteenthEntry :=
  Nat.le_trans seventeenthLarge (Nat.le_of_lt eighteenthWins)

namespace PlotScale

theorem nineteenthJump : repeatOp unit (Machine.best eighteenthEntry) eighteenthEntry < nineteenthEntry := by
  have h := eighteenthLarge
  have t : eighteenthEntry < Machine.best eighteenthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < eighteenthEntry by omega) .vx
  have r := iterMono (by omega : 4 ≤ eighteenthEntry) (Nat.le_of_lt t) (Machine.best eighteenthEntry)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans r (Nat.le_succ _)) Nat.lt_two_pow_self)
    (Suite.lower (by omega : 64 ≤ eighteenthEntry))

end PlotScale

theorem nineteenthWins : eighteenthEntry < nineteenthEntry := by
  have h := eighteenthLarge
  have t : eighteenthEntry < Machine.best eighteenthEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < eighteenthEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega : 4 ≤ eighteenthEntry)
    (by omega : 0 < Machine.best eighteenthEntry)) PlotScale.nineteenthJump

end
end TreeColors
