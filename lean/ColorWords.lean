import ColorHigman
import ColorVectors

/-! Words with bounded length and bounded letters, both growing with time. -/
namespace TreeColors
noncomputable section
namespace Words

abbrev Fits := Embeds (fun a b : Nat => a ≤ b)
def Small (k : Nat) (w : List Nat) := w.length ≤ k ∧ ∀ a ∈ w, a ≤ k
def run (n : Nat) := record Fits (fun i => Small (n+i))

end Words

def fifthEntry := Words.run fourthEntry

namespace Words

theorem options (k : Nat) : ∃ l, ∀ w, Small k w → w ∈ (l : List (List Nat)) :=
  ⟨words (List.range (k+1)) k,fun _ b => wordsMem b.1
    (fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le (b.2 i hi)))⟩

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ x, Avoid Fits (fun i => Small (n+i)) k x) (run n) :=
  recordExact (Embeds.higman naturalOrder) (fun i => options (n+i))

theorem equalWidth {d : Nat} (x y : Vectors.Vec d)
    (h : Fits (List.ofFn x) (List.ofFn y)) : Vectors.Fits x y := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at h
    cases h with
    | drop p =>
      have bad := p.short
      simp only [List.length_cons,List.length_ofFn] at bad
      omega
    | keep a p =>
      intro i
      induction i using Fin.cases with
      | zero => exact a
      | succ i => exact ih _ _ p i

/-- Use optimal vector plays in successively smaller dimensions.
The budget of a block includes every turn spent on wider words. -/
def cascade : Nat → Rate
  | 0 => fun _ => 1
  | d+1 => fun n =>
    let k := Vectors.run (d+1) n
    k + cascade d (n+k)

theorem cascadePos (d n : Nat) : 0 < cascade d n := by
  cases d with
  | zero => exact Nat.lt_succ_self _
  | succ d =>
    rw [cascade]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le n) (Vectors.rectangular d n))
      (Nat.le_add_right ..)

theorem play (d n : Nat) (v : d ≤ n) :
    ∃ z, Avoid Fits (fun i => Small (n+i)) (cascade d n) z ∧
      ∀ i, i < cascade d n → (z i).length ≤ d := by
  induction d generalizing n with
  | zero =>
    rw [cascade]
    exact ⟨fun _ => [],⟨fun _ _ => ⟨Nat.zero_le _,by simp⟩,
      fun i j l u => by change j < 1 at u;omega⟩,fun _ _ => Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨x,b,h⟩ := (Vectors.exactRun (d+1) n).1
    let k := Vectors.run (d+1) n
    obtain ⟨y,⟨c,g⟩,e⟩ := ih (n+k) (by omega)
    let z := fun i => if i < k then List.ofFn (x i) else y (i-k)
    have left (i : Nat) (l : i < k) : z i = List.ofFn (x i) := ite_eq_left l
    have right (i : Nat) (l : k ≤ i) : z i = y (i-k) := ite_eq_right (Nat.not_lt_of_le l)
    rw [cascade]
    change ∃ z, Avoid Fits (fun i => Small (n+i)) (k + cascade d (n+k)) z ∧
      ∀ i, i < k + cascade d (n+k) → (z i).length ≤ d+1
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · intro i l
      by_cases w : i < k
      · rw [left _ w]
        refine ⟨by rw [List.length_ofFn]; omega,?_⟩
        intro a ha
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
        exact b i w j
      rw [right i (by omega),show n+i = n+k+(i-k) by omega]
      exact c _ (by omega)
    · intro i j l u
      by_cases a : j < k
      · rw [left j a,left i (by omega)]
        exact fun p => h i j l a (equalWidth _ _ p)
      rw [right j (by omega)]
      by_cases o : i < k
      · rw [left i o]
        intro p
        have low := p.short
        rw [List.length_ofFn] at low
        have high := e (j-k) (by omega)
        omega
      rw [right i (by omega)]
      exact g _ _ (by omega) (by omega)
    intro i l
    by_cases o : i < k
    · rw [left _ o,List.length_ofFn]
      exact Nat.le_refl _
    rw [right i (by omega)]
    exact Nat.le.step (e _ (by omega))

theorem cascadeBound {d n} (v : d ≤ n) : cascade d n ≤ run n := by
  obtain ⟨z,p,_⟩ := play d n v
  exact (exactRun n).2 _ ⟨z,p⟩

theorem extendsVector {d n : Nat} (u : 0 < d) (v : d ≤ n) :
    Vectors.run d n < run n := by
  cases d with
  | zero => omega
  | succ d =>
    apply Nat.lt_of_lt_of_le _ (cascadeBound v)
    exact Nat.lt_add_of_pos_right (cascadePos d _)

end Words

theorem fourthLarge : 4 ≤ fourthEntry :=
  Nat.le_trans thirdLarge (Nat.le_of_lt fourthWins)

theorem fifthWins : fourthEntry < fifthEntry :=
  let h := Nat.lt_of_lt_of_le (show 0 < 4 by decide) fourthLarge
  Nat.lt_trans (Vectors.square _ h) (Words.extendsVector h (Nat.le_refl _))

end
end TreeColors
