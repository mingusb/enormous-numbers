import GalleryWorkshop

namespace Galleries
open Classical
noncomputable section

attribute [local irreducible] swatches backgrounds depth
abbrev printAt := art backgrounds

theorem colours : printAt 0 same :=
  art.atom (by unfold backgrounds;exact List.mem_cons_of_mem _ List.mem_cons_self)

theorem component {p : Plot Image} (i : Space) (h : p ∈
    (cells.map (pixel i)) ++ (cells.flatMap fun j => cells.map (merge i j)) ++
    swatches.map (matchAt i)) : printAt 0 p := by
  apply art.atom
  unfold backgrounds
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩))

theorem samples (i j) : printAt 0 (pixel i j) :=
  component i (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)))

theorem overlay (i j k) : printAt 0 (merge i j k) :=
  component i (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩)))

theorem tint (i) {f} (a : f ∈ swatches) : printAt 0 (matchAt i f) :=
  component i (List.mem_append_right _ (List.mem_map.mpr ⟨f,a,rfl⟩))

theorem across (P : Space → Prop) :
    printAt 0 (fun x y => ∀ i, P i → x.1 i = y.1 i) := by
  let m := cells.filter (fun i => decide (P i))
  apply (art.every m (fun i => pixel i i) (fun _ _ => samples _ _)).sameAs
  simp [m,cells,pixel]

theorem identical : printAt 0 Eq := by
  apply (colours.take (across fun _ => True)).sameAs
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [meet,same,funext_iff,and_comm]

end
end Galleries
