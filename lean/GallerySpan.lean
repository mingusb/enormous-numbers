import GalleryExposure

/-! A single finite class selects a whole initial segment of counters.
Two copies of this segment give a square of allowed pairs. -/

namespace Galleries
open Classical
noncomputable section

open Exchanges (eligible)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses
  Exchanges.checks Parity.depth TreeColors.hundredSecondEntry

def cover (H : Nat → Nat) (i k : Nat) := i ≤ H ((k+1)*(k+1))

theorem down (H) (j) : lower (project solid (expose (cover H) j)) := by
  intro a b i k p u v
  obtain ⟨⟨r,d,h⟩,⟨s,e,t⟩⟩ := (drawn _).mp p
  exact (drawn _).mpr ⟨⟨r,d,Nat.le_trans u h⟩,s,e,Nat.le_trans v t⟩

theorem within {j} (H) (b : eligible j) : bounded (project solid (expose (cover H) j)) := by
  obtain ⟨m,a⟩ := b
  obtain ⟨n,w⟩ := Parity.ceil (fun k => H ((k+1)*(k+1))) (List.range m)
  refine ⟨n,?_⟩
  intro c u
  obtain ⟨⟨r,s,h⟩,⟨p,t,e⟩⟩ := (drawn c).mp u
  exact ⟨Nat.lt_of_le_of_lt h (w r (List.mem_range.mpr (a r s))),
         Nat.lt_of_le_of_lt e (w p (List.mem_range.mpr (a p t)))⟩

theorem square {H : Nat → Nat} {j} (a : Spectrum.binary (cover H)) (b : eligible j) :
    (H ((j+1)*(j+1))+1)^2 ≤ score := by
  let k := H ((j+1)*(j+1))+1
  have r (c : Cell) (s : c ∈ grid k) : project solid (expose (cover H) j) c := by
    obtain ⟨u,v⟩ := inGrid.mp s
    exact (drawn _).mpr ⟨⟨j,rfl,Nat.le_of_lt_succ u⟩,j,rfl,Nat.le_of_lt_succ v⟩
  have p := deal (ordered k) (fun c h => (inGrid.mp h).2) (down H j) r
  have t : possible backgrounds solid depth (grid k).length :=
    ⟨_,_,(attainable a j).pad enough,⟨down H j,within H b⟩,p⟩
  have w := (optimum backgrounds solid depth).2 _ t
  rw [gridArea] at w
  rw [Nat.pow_two]
  exact w

theorem longAddress : ∃ j, eligible j ∧ TreeColors.hundredSecondEntry ≤ (j+1)*(j+1) := by
  obtain ⟨l,n,e⟩ := Exchanges.listAll
  have u := TreeColors.hundredSecondExact n e
  have b : l ≠ [] := by
    intro z
    have g := TreeColors.hundredSecondLarge
    rw [u,z] at g
    contradiction
  obtain ⟨j,h,q⟩ := Exchanges.peak l id b
  have d : l.length ≤ j+1 := by
    rw [← List.length_range (n:=j+1)]
    exact n.length_le_of_subset (fun {i} v => List.mem_range.mpr (Nat.lt_succ_of_le (q i v)))
  refine ⟨j,(e j).mp h,?_⟩
  rw [u]
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul d d)

theorem exceeds {H} (a : Spectrum.binary (cover H)) :
    ∃ y, TreeColors.hundredSecondEntry ≤ y ∧ (H y+1)^2 ≤ score := by
  obtain ⟨j,b,e⟩ := longAddress
  exact ⟨_,e,square a b⟩

end
end Galleries
