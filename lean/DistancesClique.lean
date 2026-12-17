import DistancesNumbers
import DistancesColor
import ColorDistances

namespace Distances
open Classical
noncomputable section

set_option maxRecDepth 4096

theorem width : columns.length = 92 := by decide

theorem enough : Rooks.rounds+4 < layers := by decide

theorem finiteRange (f : Nat → Nat) (k : Nat) : ∃ n, ∀ j, j < k → f j < n := by
  induction k with
  | zero => exact ⟨0,fun _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨n,d⟩ := ih
    refine ⟨n+f k+1,fun j h => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|t
    · omega
    have := d j t
    omega

theorem forced {x y} (p : Rooks.board Rooks.challenges x y)
    (i) (d : i ≤ Spectrum.ceiling (x+1)) : rare pattern i := by
  obtain ⟨g,q,h⟩ := p
  obtain ⟨k,r⟩ := Rooks.boundedRows g
  obtain ⟨n,e⟩ := finiteRange (fun j => Spectrum.ceiling (j+1)) k
  refine ⟨n,fun j w => ?_⟩
  obtain ⟨a,b,v,t⟩ := atSite w enough q h d
  exact Nat.lt_of_le_of_lt t (e a (r a b v))

theorem highSquare :
    ∃ x y, Rooks.auction ≤ x+1 ∧ Rooks.board Rooks.challenges x y := by
  have hi := TreeColors.ninetyFifthLarge
  change 256 ≤ Rooks.auction at hi
  obtain ⟨r,c,u,v,w⟩ := TreeColors.ninetyFifthMaximum.1
  change Rooks.separate Rooks.auction r at u
  by_cases h : ∃ i, i < Rooks.auction ∧ Rooks.auction ≤ r i+1
  · obtain ⟨i,t,l⟩ := h
    exact ⟨_,_,l,w i t⟩
  have d : ((List.range Rooks.auction).map r).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
        fun i j p e => p (u _ _ (List.mem_range.mp i) (List.mem_range.mp j) e)))
  have sub : (List.range Rooks.auction).map r ⊆ List.range (Rooks.auction-1) := by
    intro j g
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp g
    have z := Nat.lt_of_not_ge (fun u => h ⟨i,List.mem_range.mp t,u⟩)
    exact List.mem_range.mpr (by omega)
  have l := d.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at l
  omega

theorem cost :
    ∃ n, Rooks.auction ≤ n ∧ Spectrum.ceiling n < palette := by
  obtain ⟨x,y,d,w⟩ := highSquare
  exact ⟨x+1,d,span fun i _ t => forced w i t⟩

end
end Distances
