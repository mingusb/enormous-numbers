import ColorRamsey
import ColorHigman
import ColorGarden
import ColorVectorScale

/-! A relatively large homogeneous set problem. The input specifies
the number of colors, arity of subsets, and size offset independently. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ramsey

def demand (n r : Nat) (f : Rate) := n + f 0 + r

/-- The first demanded entries of f form a homogeneous increasing set
below N. Every such finite selection extends to an increasing stream. -/
def Large (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ f (demand n r f - 1) < N ∧
    ∃ c, ∀ g, Increases g → g (r-1) < demand n r f → C (chunk r (f ∘ g)) = c

def Counter (n r d N : Nat) :=
  ∃ C, (∀ l, C l < d) ∧ ¬ Large n r N C

def run (n r d : Nat) := peak (Counter n r d)

end Ramsey

def seventhEntry := Ramsey.run sixthEntry sixthEntry sixthEntry

namespace Ramsey

theorem lengthChunk (r : Nat) (f : Rate) : (chunk r f).length = r := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [chunk,List.length_cons,ih]

theorem endChunk {r : Nat} (h : 0 < r) (f : Rate) :
    (chunk r f).getD (r-1) 0 = f (r-1) := by
  induction r generalizing f with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => rfl
    | succ r =>
      have p := ih (by omega) (fun i => f (i+1))
      exact (List.getD_cons_succ).trans p

theorem leChunk {r : Nat} {f : Rate} (a : Increases f) (j : Nat) (p : j ∈ chunk r f) :
    j ≤ f (r-1) := by
  induction r generalizing f with
  | zero => cases p
  | succ r ih =>
    rw [chunk] at p
    rcases List.mem_cons.mp p with e|e
    · rw [e];exact weak a (Nat.zero_le _)
    cases r with
    | zero => cases e
    | succ r =>
      exact ih (f:=fun i => f (i+1)) (fun _ _ l => a (Nat.succ_lt_succ l)) e

def clip (l : List (List Nat)) (C : Paint) : Paint :=
  fun w => if w ∈ l then C w else 0

theorem tables (l : List (List Nat)) (d : Nat) :
    ∃ L : List Paint, ∀ C : Paint, (∀ w, C w < d) → clip l C ∈ L := by
  induction l with
  | nil => exact ⟨[fun _ => 0],fun _ _ => List.mem_singleton.mpr (funext fun _ => by simp [clip])⟩
  | cons w l ih =>
    obtain ⟨L,h⟩ := ih
    let put := fun (p : Paint) v u => if u = w then v else p u
    refine ⟨L.flatMap (fun p => (List.range d).map (put p)),fun C b => ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨_,h C b,List.mem_map.mpr ⟨_,List.mem_range.mpr (b w),?_⟩⟩
    funext u
    by_cases e : u = w <;> simp [clip,put,e]

def tuples (r t : Nat) := words (List.range (t+1)) r

def observe (r : Nat) (X : Nat → Paint) : Paint :=
  fun l => X (l.getD (r-1) 0) l

def Legal (n r d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ l, C l < d) ∧ X i = clip (tuples r i) C) ∧
    ¬ Large n r N (observe r X)

theorem menus {r : Nat} (h : 0 < r) (n d : Nat) : Menus (Legal n r d) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    rintro ⟨f,a,l,c,g⟩
    apply p.2
    refine ⟨f,a,Nat.lt_of_lt_of_le l le,c,?_⟩
    intro z s u
    have v : f (z (r-1)) < k := Nat.lt_of_le_of_lt (weak a (by omega)) l
    have w : (chunk r (f ∘ z)).getD (r-1) 0 < k := by
      rw [endChunk h]
      exact v
    unfold observe
    rw [e _ w]
    exact g z s u
  intro i
  obtain ⟨L,b⟩ := tables (tuples r i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,c,w⟩ := p.1 i l
  rw [w]
  exact b C c

theorem project {n r d N : Nat} (h : 0 < r) (p : Counter n r d N) :
    ∃ X, Legal n r d N X := by
  obtain ⟨C,b,e⟩ := p
  let X := fun i => clip (tuples r i) C
  refine ⟨X,fun _ _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,a,l,c,g⟩
  apply e
  refine ⟨f,a,l,c,?_⟩
  intro z s u
  have v := g z s u
  have m : chunk r (f ∘ z) ∈ tuples r ((f ∘ z) (r-1)) :=
    wordsMem (Nat.le_of_eq (lengthChunk _ _)) (fun _ w => List.mem_range.mpr
      (Nat.lt_succ_of_le (leChunk (compose a s) _ w)))
  unfold observe at v
  rw [endChunk h] at v
  exact (ite_eq_left m).symm.trans v

/-- Finite relatively large Ramsey theorem. -/
theorem exactRun {n r d : Nat} (h : 0 < r) (l : 0 < d) :
    Peak (Counter n r d) (run n r d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n r d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Legal n r d m X := by
      obtain ⟨m,e,p⟩ := u j
      exact ⟨m,e,project h p⟩
    obtain ⟨X,p⟩ := compactPlay (menus h n d) many
    have small (w : List Nat) : observe r X w < d := by
      let i := w.getD (r-1) 0
      obtain ⟨C,c,e⟩ := (p (i+1)).1 i (Nat.lt_succ_self _)
      change X i w < d
      rw [e]
      unfold clip
      split
      · exact c w
      exact l
    obtain ⟨f,a,c,g⟩ := infinite r d (observe r X) small
    exact (p (f (demand n r f-1)+1)).2 ⟨f,a,Nat.lt_succ_self _,c,fun z s _ => g z s⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  exact ⟨0,fun _ => 0,fun _ => l,fun ⟨_,_,w,_⟩ => Nat.not_lt_zero _ w⟩

theorem strictlyDown {x : Rate} {m : Nat} (h : ∀ i, i < m → x (i+1) < x i) :
    m + x m ≤ x 0 := by
  induction m with
  | zero => exact Nat.zero_add _ ▸ Nat.le_refl _
  | succ m ih =>
    have a := ih (fun i l => h i (by omega))
    have e := h m (Nat.lt_succ_self _)
    omega

/-- The first two selected vectors must drop in some coordinate.
Using that coordinate as the color makes a large monochromatic set
impossible, even when coloring subsets of arbitrarily high arity. -/
theorem fromVector {d r n : Nat} (l : 0 < d) (h : 2 ≤ r) :
    Vectors.run d n ≤ run n r d := by
  obtain ⟨x,b,p⟩ := (Vectors.exactRun d n).1
  let k := Vectors.run d n
  have mark (i j : Nat) : ∃ a : Fin d, i < j → j < k → x j a < x i a := by
    by_cases v : i < j ∧ j < k
    · obtain ⟨a,e⟩ := Classical.not_forall.mp (p _ _ v.1 v.2)
      exact ⟨a,fun _ _ => Nat.lt_of_not_ge e⟩
    exact ⟨⟨0,l⟩,fun r s => False.elim (v ⟨r,s⟩)⟩
  let m := fun i j => choose (mark i j)
  let C := fun w : List Nat => (m (w.getD 0 0) (w.getD 1 0)).val
  have first (f : Rate) : C (chunk r f) = (m (f 0) (f 1)).val := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2]
    rfl
  apply (exactRun (n:=n) (r:=r) (by omega) l).2 k
  refine ⟨C,fun _ => Fin.isLt _,?_⟩
  rintro ⟨f,a,e,c,g⟩
  change f (demand n r f - 1) < k at e
  have eq (i : Nat) (s : i ≤ n + f 0) : (m (f i) (f (i+1))).val = c := by
    let z := fun t => i+t
    have inc : Increases z := fun _ _ w => Nat.add_lt_add_left w _
    have u : z (r-1) < demand n r f := by unfold z demand; omega
    have q := g z inc u
    rw [first] at q
    exact q
  let j := m (f 0) (f 1)
  have lower : f 0 < k := Nat.lt_of_le_of_lt (weak a (Nat.zero_le _)) e
  have falls (i : Nat) (s : i < n + f 0 + 1) : x (f (i+1)) j < x (f i) j := by
    have u : f (i+1) < k :=
      Nat.lt_of_le_of_lt (weak a (by unfold demand;omega)) e
    have v : j = m (f i) (f (i+1)) :=
      Fin.ext ((eq 0 (Nat.zero_le _)).trans (eq i (by omega)).symm)
    rw [v]
    exact choose_spec (mark _ _) (a (Nat.lt_succ_self _)) u
  have z := strictlyDown (x:=fun i => x (f i) j) falls
  have w := b _ lower j
  change n+f 0+1 + x (f (n+f 0+1)) j ≤ x (f 0) j at z
  omega

end Ramsey

theorem sixthLarge : 4 ≤ sixthEntry :=
  Nat.le_trans fifthLarge (Nat.le_of_lt sixthWins)

theorem seventhWins : sixthEntry < seventhEntry :=
  have h := Nat.lt_of_lt_of_le (show 0 < 4 by decide) sixthLarge
  Nat.lt_of_lt_of_le (Vectors.square _ h)
    (Ramsey.fromVector h (Nat.le_trans (show 2 ≤ 4 by decide) sixthLarge))

theorem seventhScale : arrows sixthEntry (sixthEntry-2) sixthEntry < seventhEntry :=
  Nat.lt_of_lt_of_le (Vectors.above _ sixthLarge)
    (Ramsey.fromVector (Nat.lt_of_lt_of_le (by decide : 0 < 4) sixthLarge)
      (Nat.le_trans (show 2 ≤ 4 by decide) sixthLarge))

end
end TreeColors
