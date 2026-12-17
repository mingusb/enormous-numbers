import ColorSymmetry

namespace TreeColors
open Classical
noncomputable section
namespace Relabel
open Vectors Ideals

theorem finiteChoices (t : Nat) : ∃ L : List Sheet, ∀ s, Bounds t s → s ∈ L := by
  have w (d) : ∃ l : List (Poly d), ∀ p, Small t p → p ∈ l := by
    obtain ⟨u,a⟩ := boxes d t
    obtain ⟨l,h⟩ := masks u
    refine ⟨l,fun p b => ?_⟩
    have m : Ideals.mask u p = p := by
      funext y
      by_cases v : y ∈ u
      · exact ite_eq_left v
      have n : p y = false := Bool.eq_false_iff.mpr (fun e => v (a _ (b _ e)))
      simp [Ideals.mask,v,n]
    exact m ▸ h p
  obtain ⟨L,r⟩ := Classical.axiomOfChoice w
  refine ⟨(List.range (t^3+1)).flatMap (fun d => (L d).map (Sigma.mk d)),?_⟩
  rintro ⟨d,p⟩ ⟨e,u⟩
  exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le e),List.mem_map_of_mem
    (r d p u)⟩

theorem options (n) : Menus (Play n) := by
  constructor
  · intro k m s t w v h i a
    have e := h i (by omega)
    rw [← v i a]
    exact ⟨e.1,fun u => e.2 (carry (fun _ ⟨j,b,y⟩ => ⟨j,b,(v _ (by omega)).trans y⟩) u)⟩
  intro i
  obtain ⟨l,h⟩ := finiteChoices (n+i)
  exact ⟨l,fun e u => h _ (u i e).1⟩

theorem exactRun (n : Nat) :
    Peak (fun k => ∃ s, Play n k s) (run n) := by
  apply finitePlay (options n) ⟨fun _ => ⟨0,fun _ => false⟩,fun _ h => by omega⟩
  intro s v
  have u (i) := v (i+1) i (Nat.lt_succ_self _)
  obtain ⟨i,k⟩ := stops s (fun j => ⟨_,(u j).1.2⟩)
  exact (u i).2 k

open Abelian
variable {d e : Nat}

def slots (r) (x : Vec d) := (List.finRange d).filter (fun i => decide (r < x i))

theorem size (r) (x : Vec d) : rank r (List.ofFn x) = (slots r x).length := by
  have g (s) : rank r s = (s.filter fun i => decide (r < i)).length := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      by_cases l : r < a <;> simp [rank,l,ih]
  have t : List.ofFn x = (List.finRange d).map x := by
    apply List.ext_getElem <;> simp
  rw [g,t,List.filter_map,List.length_map]
  rfl

theorem increases {x : Vec d} {y : Vec e} {f : Fin d → Fin e} (m : Injects f)
    (b : ∀ i, x i ≤ y (f i)) (r) :
    rank r (List.ofFn x) ≤ rank r (List.ofFn y) := by
  have a : ((slots r x).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.Pairwise.filter _ (List.nodup_finRange _)).imp
      (fun {_ _} u z => u (m _ _ z))
  have g : (slots r x).map f ⊆ slots r y := by
    intro i v
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp v
    have w : r < x j := of_decide_eq_true (List.mem_filter.mp t).2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,
      decide_eq_true (Nat.lt_of_lt_of_le w (b j))⟩
  rw [size,size]
  simpa using a.length_le_of_subset g

end Relabel

end
end TreeColors
