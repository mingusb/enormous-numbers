import ColorPartite

namespace TreeColors
open Classical
noncomputable section
namespace Partite
open Query Suite
variable {n k : Nat}

def pairsBelow (k : Nat) := (pairs (List.range k)).filter (fun p => decide (p.1 < p.2))
def seed : Links Tape := fun _ j x _ => x j = true

theorem initial (k : Nat) (H : Shape) {f} (a : Increases f) :
    ∃ w : Nat → Tape, (∀ i, w i ∈ inputs k) ∧
      ∀ i j, f j < k → (seed (f i) (f j) (w i) (w j) ↔ H i j) := by
  let t := fun i u => decide (∃ b, f b = u ∧ H i b)
  let w := fun i => choose (sampleOf k (t i))
  have d (i) : w i ∈ inputs k ∧ Agree k (t i) (w i) := choose_spec (sampleOf k (t i))
  refine ⟨w,fun i => (d i).1,?_⟩
  intro i j u
  rw [seed,← (d i).2 _ u]
  unfold t
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨b,e,h⟩
    have q : b = j := by
      rcases Nat.lt_trichotomy b j with s|s|s
      · have := a s;omega
      · exact s
      have := a s;omega
    exact q ▸ h
  exact fun h => ⟨j,rfl,h⟩

theorem sufficient (h : 0 < n) (u : Ramsey.run n 2 n < k) :
    ∃ t, supports n t := by
  have v : inputs k ≠ [] := by
    intro e
    have l := Suite.length k
    rw [e,List.length_nil] at l
    have q : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  obtain ⟨Y,M,G,w,z⟩ := allPairs h (pairsBelow k)
    (fun p b => of_decide_eq_true (List.mem_filter.mp b).2) v seed
  refine ⟨_,k,Y,M,G,w,rfl,?_⟩
  intro C d
  obtain ⟨p,e,D,t,r⟩ := z C d
  let A : Ramsey.Paint := fun l => D (l.getD 0 0) (l.getD 1 0)
  have exist : Ramsey.Large n 2 k A := by
    apply Classical.byContradiction
    intro bad
    exact Nat.not_le_of_lt u ((Ramsey.exactRun (by decide : 0 < 2) h).2 k
      ⟨A,fun _ => t ..,bad⟩)
  obtain ⟨f,a,s,c,o⟩ := exist
  refine ⟨f,a,s,c,?_⟩
  intro H
  obtain ⟨m,b,l⟩ := initial k H a
  refine ⟨fun i => p (f i) (m i),fun i => e.1 _ _ (b i),?_⟩
  intro i j ij q
  have lt : f i < f j := a ij
  have fk : f j < k := Nat.lt_of_le_of_lt (Ramsey.weak a (by omega)) s
  have y := (e.2 _ _ lt _ (b i) _ (b j)).trans (l i j fk)
  refine ⟨y,?_⟩
  intro he
  have mem : (f i, f j) ∈ pairsBelow k := by
    simp [pairsBelow,pairs,lt,fk,Nat.lt_trans lt fk]
  have v := r _ _ mem _ (b i) _ (b j) ((l i j fk).mpr he)
  let g : Rate := fun u => if u = 0 then i else j+(u-1)
  have gi : Increases g := by
    intro a b z
    unfold g
    split <;> split <;> omega
  have color : D (f i) (f j) = c := by
    have ok := o g gi (show j < Ramsey.demand n 2 f from q)
    simpa [A,Ramsey.chunk,g] using ok
  exact v.trans color

theorem least (h : 0 < n) : supports n (size n) ∧ ∀ t, supports n t → size n ≤ t :=
  minimumSpec (sufficient h (Nat.lt_succ_self _))

theorem complete (h : 0 < n) : Ramsey.run n 2 n < size n := by
  obtain ⟨k,X,L,G,v,e,w⟩ := (least h).1
  obtain ⟨C,t,r⟩ := (Ramsey.exactRun (n:=n) (by decide : 0 < 2) h).1
  have b : k ≤ size n := by
    rw [← e]
    exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr v)
  apply Nat.lt_of_not_ge
  intro u
  obtain ⟨f,a,s,c,g⟩ := w (fun i j _ _ => C [i,j]) (fun _ _ _ _ => t _)
  obtain ⟨m,_,p⟩ := g (fun _ _ => True)
  apply r
  refine ⟨f,a,Nat.lt_of_lt_of_le s (Nat.le_trans b u),c,?_⟩
  intro l inc last
  exact (p (l 0) (l 1) (inc (by decide)) last).2 trivial

theorem lower (h : 4 ≤ n) : PlotScale.unit n < size n := by
  have r := Reactor.payoff h
  have w := Vectors.lower n n
  have d := Ramsey.fromVector (n:=n) (by omega : 0 < n) (by decide : 2 ≤ 2)
  have f := complete (by omega : 0 < n)
  omega

end Partite

theorem fortySeventhLarge : 256 ≤ fortySeventhEntry :=
  Nat.le_trans fortySixthLarge (Nat.le_of_lt fortySeventhWins)

namespace PlotScale
theorem fortyEighthJump : unit fortySeventhEntry < fortyEighthEntry :=
  Partite.lower (Nat.le_trans (by decide) fortySeventhLarge)
end PlotScale

theorem fortyEighthWins : fortySeventhEntry < fortyEighthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortySeventhLarge)) PlotScale.fortyEighthJump

end
end TreeColors
