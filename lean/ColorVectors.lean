import ColorCompact

/-! Controlled Dickson sequences. At move i the largest permitted
coordinate is n + i. An earlier vector may never fit in a later vector. -/
namespace TreeColors
noncomputable section
namespace Vectors

abbrev Vec (d : Nat) := Fin d → Nat
def Fits {d} (a b : Vec d) := ∀ i, a i ≤ b i
def Box {d} (n : Nat) (a : Vec d) := ∀ i, a i ≤ n

def run (d n : Nat) := record (@Fits d) (fun t => Box (n+t))

end Vectors

/-- The length of the longest legal play in a square box, initially
allowing one unit of coordinate value per dimension. -/
def fourthEntry := Vectors.run thirdEntry thirdEntry

namespace Vectors

def consV {d} (a : Nat) (v : Vec d) : Vec (d+1) := Fin.cases a v

theorem boxes (d n : Nat) : ∃ l : List (Vec d), ∀ v, Box n v → v ∈ l := by
  induction d with
  | zero =>
    refine ⟨[default],fun v _ => ?_⟩
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ d ih =>
    obtain ⟨xs,h⟩ := ih
    refine ⟨(List.range (n+1)).flatMap (fun i => xs.map (consV i)),fun v b => ?_⟩
    let w := fun i : Fin d => v i.succ
    have e : consV (v 0) w = v := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    exact List.mem_flatMap.mpr ⟨v 0,List.mem_range.mpr (Nat.lt_succ_of_le (b 0)),
      List.mem_map.mpr ⟨w,h w (fun i => b i.succ),e⟩⟩

theorem dickson (d : Nat) : Inevitable (@Fits d) := by
  induction d with
  | zero => exact fun _ => ⟨0,1,by decide,fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro x
    obtain ⟨f,h,g⟩ := risingPart (fun i => x i 0)
    obtain ⟨i,j,l,e⟩ := ih (fun k a => x (f k) a.succ)
    refine ⟨f i,f j,h l,?_⟩
    intro a
    induction a using Fin.cases with
    | zero => exact g l
    | succ a => exact e a

theorem exactRun (d n : Nat) :
    Peak (fun k => ∃ x, Avoid (@Fits d) (fun i => Box (n+i)) k x) (run d n) :=
  recordExact (dickson d) (fun i => boxes d (n+i))

/-- A bad sequence indexed by its current budget, from n through m−1. -/
def Path (d n m : Nat) :=
  ∃ x : Nat → Vec d, (∀ t, n ≤ t → t < m → Box t (x t)) ∧
    ∀ s t, n ≤ s → s < t → t < m → ¬Fits (x s) (x t)

theorem pathLength {d n m} (p : Path d n m) : m - n ≤ run d n := by
  obtain ⟨x,b,h⟩ := p
  apply (exactRun d n).2
  exact ⟨fun i => x (n+i),fun i l => b (n+i) (by omega) (by omega),
    fun i j a c => h (n+i) (n+j) (by omega) (by omega) (by omega)⟩

/-- The endpoint of the strategy, expressed in units of the current budget. -/
def finish : Nat → Rate
  | 0 => fun n => n+1
  | d+1 => fun n => repeatOp (finish d) (n+1) n

theorem iterGE {f : Rate} (h : ∀ n, n < f n) (i n : Nat) :
    n + i ≤ repeatOp f i n := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (h _)

theorem further (d n : Nat) : n < finish d n := by
  induction d generalizing n with
  | zero => exact Nat.lt_succ_self _
  | succ d ih =>
    rw [finish]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right n n)
      (iterGE ih n n)) (ih _)

theorem turn {A : Type} (f : A → A) (i : Nat) (n : A) :
    repeatOp f (i+1) n = repeatOp f i (f n) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg f ih

/-- A new coordinate separates successive blocks. Inside a block
we spend the entire available budget in the other coordinates. -/
theorem blocks {d : Nat} (paths : ∀ n, Path d n (finish d n))
    (k n : Nat) (l : k ≤ n+1) :
    let m := repeatOp (finish d) k n
    ∃ x : Nat → Vec (d+1), (∀ t, n ≤ t → t < m → Box t (x t) ∧ x t 0 < k) ∧
      ∀ s t, n ≤ s → s < t → t < m → ¬Fits (x s) (x t) := by
  induction k generalizing n with
  | zero =>
    simp only [repeatOp]
    exact ⟨default,fun _ _ _ => by omega,fun _ _ _ _ _ => by omega⟩
  | succ k ih =>
    rw [turn]
    let m := finish d n
    have r : n < m := further d n
    obtain ⟨x,b,h⟩ := paths n
    obtain ⟨y,c,g⟩ := ih m (by omega)
    let z := fun i => if i < m then consV k (x i) else y i
    refine ⟨z,?_,?_⟩
    · intro t a e
      unfold z
      by_cases w : t < m
      · rw [ite_eq_left w]
        refine ⟨?_,Nat.lt_succ_self k⟩
        intro i
        induction i using Fin.cases with
        | zero => exact (show k ≤ t by omega)
        | succ i => exact b t a w i
      rw [ite_eq_right w]
      have v := c t (by omega) e
      exact ⟨v.1,Nat.lt_succ_of_lt v.2⟩
    intro s t a e u
    unfold z
    by_cases v : t < m
    · rw [ite_eq_left v,ite_eq_left (show s < m by omega)]
      exact fun p => h s t a e v (fun j => p j.succ)
    rw [ite_eq_right v]
    by_cases w : s < m
    · rw [ite_eq_left w]
      exact fun p => Nat.not_le_of_lt (c t (by omega) u).2 (p 0)
    rw [ite_eq_right w]
    exact g s t (by omega) e u

theorem strategy (d n : Nat) : Path d n (finish d n) := by
  induction d generalizing n with
  | zero =>
    change Path 0 n (n+1)
    exact ⟨default,fun _ _ _ i => Fin.elim0 i,fun _ _ _ _ _ => by omega⟩
  | succ d ih =>
    obtain ⟨x,b,h⟩ := blocks ih (n+1) n (Nat.le_refl _)
    rw [finish]
    exact ⟨x,fun t a e => (b t a e).1,h⟩

theorem lower (d n : Nat) : finish d n - n ≤ run d n :=
  pathLength (strategy d n)

theorem double (d n : Nat) : n+n+1 ≤ finish (d+1) n := by
  rw [finish]
  exact iterGE (further d) (n+1) n

theorem rectangular (d n : Nat) : n < run (d+1) n := by
  have a := double d n
  have b := lower (d+1) n
  omega

theorem square (n : Nat) (h : 0 < n) : n < run n n := by
  cases n with
  | zero => omega
  | succ k => exact rectangular _ _

theorem grows (d : Nat) : Grows (finish (d+2)) := by
  intro n
  have aux (i : Nat) : 2^i ≤ repeatOp (finish (d+1)) (i+1) n := by
    induction i with
    | zero => exact Nat.le_trans (Nat.le_add_left 1 n) (iterGE (further _) 1 n)
    | succ i ih =>
      rw [Nat.pow_succ,repeatOp]
      have l := double d (repeatOp (finish (d+1)) (i+1) n)
      omega
  rw [finish]
  exact aux n

end Vectors

set_option exponentiation.threshold 600 in
theorem thirdLarge : 4 ≤ thirdEntry :=
  Nat.le_trans (by decide +kernel : 4 ≤ 2^512)
    (Nat.le_trans (Nat.le_of_lt (rises secondGrowth _)) (Nat.le_of_lt thirdWins))

theorem fourthWins : thirdEntry < fourthEntry :=
  Vectors.square _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) thirdLarge)

end
end TreeColors
