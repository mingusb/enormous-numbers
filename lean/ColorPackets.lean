import ColorSums
import ColorParty
import ColorFiniteModel

/-! A relatively large finite block sums problem. A coordinate x represents
the positive integer x+1, so the cost of all terms is the sum of their
positive representatives. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Ramsey

def Large (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ cost f (demand n r f) ≤ N ∧
    ∃ c, ∀ w, Packet f (demand n r f) 0 w → w.length = r → C w = c

def Counter (n r d N : Nat) := ∃ C, (∀ w, C w < d) ∧ ¬Large n r N C

def run (n r d : Nat) := peak (Counter n r d)

end Blocks

def thirteenthEntry := Blocks.run twelfthEntry twelfthEntry twelfthEntry

namespace Blocks
open Ramsey

def weight : List Nat → Nat
  | [] => 0
  | x::w => x+1 + weight w

theorem costMono (f : Rate) {i j} (e : i ≤ j) : cost f i ≤ cost f j := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih => rw [cost]; omega

theorem costBase (f : Rate) (i) : i ≤ cost f i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [cost]; omega

theorem paid {f N i w} (a : Packet f N i w) (h : i ≤ N) :
    cost f i + weight w ≤ cost f N := by
  induction a with
  | done => exact costMono f h
  | @fresh i j w b e _ ih =>
    have z := ih e
    have t := costMono f b
    rw [cost] at z
    rw [weight]
    omega
  | @merge i j y w b e _ ih =>
    have z := ih e
    have t := costMono f b
    rw [cost,weight] at z
    rw [weight,plus]
    omega

theorem height {x : Nat} {w} (h : x ∈ w) : x < weight w := by
  induction w with
  | nil => cases h
  | cons y w ih =>
    rw [weight]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    have := ih e
    omega

def index (w : List Nat) := weight w - 1
def see (X : Nat → Paint) : Paint := fun w => X (index w) w

def Legal (n r d N : Nat) (X : Nat → Paint) :=
  (∀ i, i < N → ∃ C, (∀ w, C w < d) ∧ X i = clip (tuples r i) C) ∧
    ¬Large n r N (see X)

theorem menus {r : Nat} (h : 0 < r) (n d : Nat) : Menus (Legal n r d) := by
  constructor
  · intro k m x y le e p
    constructor
    · intro i l
      rw [← e i l]
      exact p.1 i (by omega)
    rintro ⟨f,a,l,c,g⟩
    apply p.2
    refine ⟨f,a,Nat.le_trans l le,c,?_⟩
    intro w t u
    have z := paid t (Nat.zero_le _)
    have s := costBase f (demand n r f)
    have pos : 0 < demand n r f := by unfold demand; omega
    have j : index w < k := by unfold index; omega
    unfold see
    rw [e _ j]
    exact g w t u
  intro i
  obtain ⟨L,b⟩ := tables (tuples r i) d
  refine ⟨L,?_⟩
  intro m x l p
  obtain ⟨C,c,w⟩ := p.1 i l
  rw [w]
  exact b C c

theorem project {n r d N : Nat} (p : Counter n r d N) :
    ∃ X, Legal n r d N X := by
  obtain ⟨C,b,e⟩ := p
  let X := fun i => clip (tuples r i) C
  refine ⟨X,fun _ _ => ⟨C,b,rfl⟩,?_⟩
  rintro ⟨f,a,l,c,g⟩
  apply e
  refine ⟨f,a,l,c,?_⟩
  intro w t u
  have m : w ∈ tuples r (index w) := by
    apply wordsMem (Nat.le_of_eq u)
    intro i j
    apply List.mem_range.mpr
    have := height j
    unfold index
    omega
  exact (ite_eq_left m).symm.trans (g w t u)

theorem exactRun {n r d : Nat} (h : 0 < r) (l : 0 < d) :
    Peak (Counter n r d) (run n r d) := by
  have stop : ¬∀ j, ∃ N ≥ j, Counter n r d N := by
    intro u
    have many (j : Nat) : ∃ m ≥ j, ∃ X, Legal n r d m X := by
      obtain ⟨m,e,p⟩ := u j
      exact ⟨m,e,project p⟩
    obtain ⟨X,p⟩ := compactPlay (menus h n d) many
    have small (w : List Nat) : see X w < d := by
      obtain ⟨C,c,e⟩ := (p (index w + 1)).1 (index w) (Nat.lt_succ_self _)
      unfold see
      rw [e]
      unfold clip
      split
      · exact c w
      exact l
    obtain ⟨f,a,_,c,g⟩ := Blocks.infinite r d (see X) small
    exact (p (cost f (demand n r f))).2 ⟨f,a,Nat.le_refl _,c,g _⟩
  obtain ⟨m,b⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=m)
  · exact fun j v => Nat.le_of_not_ge (fun e => b ⟨j,e,v⟩)
  refine ⟨0,fun _ => 0,fun _ => l,?_⟩
  rintro ⟨f,_,w,_⟩
  have s := costBase f (demand n r f)
  unfold demand at *
  omega

theorem singles {N i : Nat} {f g : Rate} (r : Nat)
    (a : Increases g) (z : i ≤ g 0) (b : g (r-1) < N) :
    Packet f N i (chunk r (f ∘ g)) := by
  induction r generalizing i g with
  | zero => exact .done
  | succ r ih =>
    have t := Nat.lt_of_le_of_lt (weak a (Nat.zero_le _)) b
    rw [chunk]
    apply Packet.fresh z t
    cases r with
    | zero => exact .done
    | succ r =>
      exact ih (g:=fun j => g (j+1)) (fun _ _ w => a (Nat.succ_lt_succ w))
        (a (Nat.lt_succ_self _)) b

theorem priorCost {f} (a : Increases f) (i : Nat) :
    i*(i+1) ≤ 2*cost f i := by
  have b (j : Nat) : j ≤ f j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.lt_of_le_of_lt ih (a (Nat.lt_succ_self _))
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have := b i
    rw [cost,Nat.succ_mul,Nat.mul_succ i (i+1)]
    omega

/-- Even if the blocks are forced to be singletons, the earlier terms
consume at least the indicated triangular number of positive units. -/
theorem fromRamsey {n r d} (h : 0 < r) (l : 0 < d) :
    Ramsey.run n r d + (n+r-1)*(n+r)/2 ≤ run n r d := by
  obtain ⟨C,b,e⟩ := (Ramsey.exactRun (n:=n) h l).1
  apply (exactRun (n:=n) h l).2
  refine ⟨C,b,?_⟩
  rintro ⟨f,a,t,c,y⟩
  apply e
  refine ⟨f,a,?_,c,fun g s v =>
    y _ (singles r s (Nat.zero_le _) v) (lengthChunk _ _)⟩
  let i := demand n r f - 1
  have w : n+r ≤ demand n r f := by unfold demand; omega
  have z : i+1 = demand n r f := by unfold i; omega
  have m := Nat.mul_le_mul (show n+r-1 ≤ i by omega) (show n+r ≤ i+1 by omega)
  have v := priorCost a i
  have j : cost f (demand n r f) = cost f i + f i + 1 := by
    conv => lhs; rw [← z,cost]
  change f i < _
  omega

end Blocks

theorem twelfthLarge : 64 ≤ twelfthEntry :=
  Nat.le_trans eleventhLarge (Nat.le_of_lt twelfthWins)

namespace PlotScale

theorem thirteenthJump : unit twelfthEntry < thirteenthEntry := by
  have h := twelfthLarge
  have p : 0 < twelfthEntry := by omega
  exact Nat.lt_of_lt_of_le (Vectors.above _ (by omega : 4 ≤ twelfthEntry))
    (Nat.le_trans (Ramsey.fromVector p (by omega : 2 ≤ twelfthEntry))
      (Nat.le_trans (Nat.le_add_right _ _) (Blocks.fromRamsey p p)))

end PlotScale

theorem thirteenthWins : twelfthEntry < thirteenthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 64) twelfthLarge))
    PlotScale.thirteenthJump

end
end TreeColors
