import BinderyCatalogue
import BinderyCost

namespace Bindery
open Classical
noncomputable section

open Locks TreeColors

theorem lastPair {l} (p : 1 < order l) :
    ∃ i j, allowed l i j ∧ order l ≤ factorial (max i j + 1) := by
  obtain ⟨n,w⟩ := limited l
  induction n with
  | zero => exact absurd (upper w) (Nat.not_le.mpr p)
  | succ n ih =>
    by_cases b : limits l n
    · exact ih b
    have v : ∃ i j, allowed l i j ∧ n ≤ max i j := by
      apply Classical.byContradiction
      intro no
      apply b
      intro i j a
      have e : ¬ n ≤ max i j := fun k => no ⟨_,_,a,k⟩
      omega
    obtain ⟨i,j,d,h⟩ := v
    exact ⟨i,j,d,Nat.le_trans (upper w) (ninetySeventhFactor (Nat.succ_le_succ h))⟩

def included (b : List Catalogue) (m : Nat) := ∀ i, i < m → listed b i

theorem reach {f} (e : Spectrum.binary (fun i j => i ≤ tranche f j)) :
    ∃ n, ninetySeventhEntry ≤ n ∧ included catalogues (f n + 1) := by
  have p : 1 < order authorizations :=
    Nat.lt_of_lt_of_le (by decide : 1 < 256) ninetySeventhLarge
  obtain ⟨i,j,⟨g,u,⟨k,w⟩,d⟩,a⟩ := lastPair p
  refine ⟨_,a,?_⟩
  rcases Nat.le_total i j with t|t
  · rw [Nat.max_eq_right t]
    exact fun _ h => retained e (usable u).turn
      (k:=k) (fun x y v => And.symm (w y x v)) d _ (Nat.le_of_lt_succ h)
  rw [Nat.max_eq_left t]
  exact fun _ h => retained e (usable u) w d _ (Nat.le_of_lt_succ h)

theorem copiesAtLeast {b n} (u : included b n) (d : Nat) :
    (d+1)*n ≤ minimum b + 2^d := by
  obtain ⟨a,w⟩ := index b
  have l : n ≤ a.length := by
    rw [← List.length_range (n:=n)]
    exact List.nodup_range.length_le_of_subset
      fun i x => (w.2 _).mpr (u i (List.mem_range.mp x))
  exact Nat.le_trans (Nat.mul_le_mul_left _ l) (floorCost w (optimum _).1 d)

end
end Bindery
