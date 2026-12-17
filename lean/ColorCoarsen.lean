import ColorFusion

namespace TreeColors
open Classical
noncomputable section
namespace Dual
open Alphabet Ramsey

def marks (p : Partition) (i : Nat) := p.cut (i+1)
def bound (n k : Nat) (p : Partition) := n + p.cut 1 + k
def Found (n k N : Nat) (C : Paint) :=
  ∃ p : Partition, p.cut (bound n k p) < N ∧
    ∃ c, ∀ q : Partition, q.cut k ≤ bound n k p → C ((q.comp p).pre k) = c
def Counter (n k d N : Nat) :=
  ∃ C, (∀ w, C w < d) ∧ ¬Found n k N C
def run (n k d : Nat) := peak (Counter n k d)

end Dual

def thirtyThirdEntry := Dual.run thirtySecondEntry thirtySecondEntry thirtySecondEntry

namespace Dual
open Alphabet Ramsey

def display (X : Nat → Paint) : Paint := fun w => X w.length w
def Prefix (n k d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (menu k i) C) ∧
    ¬Found n k N (display X)

theorem menus (n k d) : Menus (Prefix n k d) := by
  constructor
  · intro i m x y le e z
    constructor
    · intro j h
      rw [← e _ h]
      exact z.1 j (by omega)
    rintro ⟨p,g,c,s⟩
    apply z.2
    refine ⟨p,Nat.lt_of_lt_of_le g le,c,?_⟩
    intro q b
    have a : ((q.comp p).pre k).length < i := by
      rw [Partition.len]
      exact Nat.lt_of_le_of_lt (weak p.inc b) g
    unfold display
    rw [e _ a]
    exact s _ b
  intro i
  obtain ⟨L,t⟩ := tables (menu k i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,b,e⟩ := p.1 i l
  rw [e];exact t C b

theorem exactRun {d} (n k) (h : 0 < d) : Peak (Counter n k d) (run n k d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n k d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Prefix n k d m X := by
      obtain ⟨m,a,C,b,t⟩ := u j
      refine ⟨m,a,fun i => clip (menu k i) C,fun _ _ => ⟨C,b,rfl⟩,?_⟩
      rintro ⟨p,e,c,y⟩
      apply t
      refine ⟨p,e,c,?_⟩
      intro q b
      have a := y q b
      simp only [display,clip] at a
      rwa [ite_eq_left (has ((q.comp p).colors k) (Nat.le_refl _))] at a
    obtain ⟨X,H⟩ := compactPlay (menus n k d) many
    have b (w) : display X w < d := by
      obtain ⟨C,t,e⟩ := (H (w.length+1)).1 w.length (Nat.lt_succ_self _)
      unfold display
      rw [e]
      unfold clip;split
      · exact t _
      exact h
    obtain ⟨p,c,y⟩ := infinite k _ b
    exact (H (p.cut (bound n k p)+1)).2 ⟨p,Nat.lt_succ_self _,c,fun q _ => y q⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => h,fun ⟨_,w,_⟩ => Nat.not_lt_zero _ w⟩

theorem chooseCuts {f : Rate} (l : Increases f) :
    ∃ p : Partition, ∀ i, p.cut (i+1) = f i+1 := by
  let u := fun i => if h : ∃ j, f j+1 = i then choose h + 1 else 0
  let v := fun i => match i with
    | 0 => 0
    | j+1 => f j + 1
  have hit (i) : u (v i) = i := by
    cases i with
    | zero => simp [u,v]
    | succ i =>
      have s : ∃ j, f j+1 = f i+1 := ⟨i,rfl⟩
      change u (f i+1) = i+1
      rw [show u (f i+1) = choose s + 1 from dite_eq_left s]
      have a := choose_spec s
      rcases Nat.lt_trichotomy (choose s) i with b|b|b
      · have := l b;omega
      · rw [b]
      have := l b;omega
  have before (i j) (e : i < v j) : u i < j := by
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ e)
    | succ j =>
      change i < f j+1 at e
      unfold u
      split
      · rename_i t
        have a := choose_spec t
        exact Nat.succ_lt_succ (reflect l (by omega))
      omega
  exact ⟨⟨u,v,hit,before⟩,fun _ => rfl⟩

theorem indices {p q : Partition} {k} (e : p.pre k = q.pre k) {i} (l : i < k) :
    p.cut i ≤ q.cut i := by
  apply Nat.le_of_not_gt
  intro t
  have z := p.before (q.cut i) i t
  rw [Partition.agree e _ (Nat.lt_trans t (p.inc l)),q.hit] at z
  exact Nat.lt_irrefl _ z

theorem sameMarks {p q : Partition} {k} (e : p.pre k = q.pre k) :
    chunk k (marks p) = chunk k (marks q) := by
  apply KeySet.sameChunk
  intro i b
  rcases Nat.eq_or_lt_of_le b with a|a
  · change i+1 = k at a
    unfold marks
    rw [a,Partition.cutEq e]
  exact Nat.le_antisymm (indices e a) (indices e.symm a)

def read (C : Paint) (k : Nat) : Paint := fun w =>
  if h : ∃ p : Partition, p.pre k = w then C (chunk k (marks (choose h))) else 0

theorem readOff (C k p) : read C k (Partition.pre p k) = C (chunk k (marks p)) := by
  have e : ∃ q : Partition, q.pre k = p.pre k := ⟨p,rfl⟩
  rw [read,dite_eq_left e,sameMarks (choose_spec e)]

theorem fromRamsey {n k d} (a : 0 < k) (b : 0 < d) : Ramsey.run n k d ≤ run n k d := by
  obtain ⟨C,z,h⟩ := (Ramsey.exactRun (n:=n) a b).1
  apply (exactRun n k b).2
  refine ⟨read C k,fun w => ?_,?_⟩
  · unfold read;split
    · exact z _
    exact b
  rintro ⟨p,e,c,v⟩
  apply h
  have same : demand n k (marks p) = bound n k p := rfl
  have u : 0 < bound n k p := by unfold bound;omega
  refine ⟨marks p,fun _ _ i => p.inc (Nat.succ_lt_succ i),?_,c,?_⟩
  · rw [same,marks,Nat.sub_add_cancel u]
    exact e
  intro g l r
  obtain ⟨q,t⟩ := chooseCuts l
  have y : q.cut k ≤ bound n k p := by
    rw [same] at r
    have j := t (k-1)
    rw [Nat.sub_add_cancel a] at j
    omega
  have w := v q y
  have m : marks (q.comp p) = marks p ∘ g :=
    funext (fun i => congrArg p.cut (t i))
  rwa [readOff,m] at w

theorem lower {n} (p : 4 ≤ n) : PlotScale.unit n < run n n n :=
  Nat.lt_of_lt_of_le (Vectors.above n p) (Nat.le_trans
    (Ramsey.fromVector (by omega : 0 < n) (by omega : 2 ≤ n)) (fromRamsey (by omega) (by omega)))

end Dual

theorem thirtySecondLarge : 256 ≤ thirtySecondEntry :=
  Nat.le_trans thirtyFirstLarge (Nat.le_of_lt thirtySecondWins)

namespace PlotScale
theorem thirtyThirdJump : unit thirtySecondEntry < thirtyThirdEntry :=
  Dual.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtySecondLarge)
end PlotScale

theorem thirtyThirdWins : thirtySecondEntry < thirtyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtySecondLarge)) PlotScale.thirtyThirdJump

end
end TreeColors
