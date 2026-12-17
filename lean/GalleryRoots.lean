import GalleryConcordance

namespace Galleries
open Classical
noncomputable section

open Exchanges (Lens labels fixed scans)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def constant (i : Nat) : Swatch := fun _ => (standards[i]?).getD (grey 0)

theorem fixedSwatches : represents (fixed.map (fun p _ => p))
    (standards.map (fun a _ => a)) := by
  let ids := [4,3,1,0,2,8,7,9,5,6,13,14,15,10,11,12]
  have h : (fixed.map (fun p _ => p)).map adapt = ids.map constant := by rfl
  intro f b
  have t := List.mem_map_of_mem (f:=adapt) b
  rw [h] at t
  obtain ⟨i,a,rfl'⟩ := List.mem_map.mp t
  have u : ∀ i ∈ ids, i < standards.length := by decide
  rw [← rfl']
  exact List.mem_map.mpr ⟨_,List.getElem_mem (u _ a),by funext t;simp [constant,u _ a]⟩

abbrev lightOrder := [8,8,9,0,2,3,4,1,5,11,10,12,13]
abbrev pictures : List (Tool Tile) := [fun a _ => a,Tile.lay]
abbrev levels := blend.map (fun f a b => grey (f a b))

theorem lampTable (i j) : (List.range 16).map (fun k => adapt (look labels i j k)) =
    [pick Palette.images pictures i j 0, pick Palette.images pictures i j 1,
     pick Palette.images pictures j i 0] ++
    [pick Palette.light levels i j 8, pick Palette.light levels j i 8] ++
    (lightOrder.drop 2).map (pick Palette.light levels i j) := by
  change (fun t => draw (mail (t.images i))) ::
    (fun t => draw (Exchanges.attach (mail (t.images i)) (mail (t.images j)))) ::
    (fun t => draw (mail (t.images j))) ::
    ((List.range 16).drop 3).map (fun k => adapt (look labels i j k)) = _
  simp only [added,drawMail]
  rfl

theorem allPrimary : represents ((fixed.map (fun p _ => p)) ++ scans labels 16) primary := by
  intro f h
  unfold primary
  rcases List.mem_append.mp h with e|e
  · exact List.mem_append_left _ (List.mem_append_left _ (fixedSwatches _ e))
  obtain ⟨i,_,v⟩ := List.mem_flatMap.mp e
  obtain ⟨j,_,a⟩ := List.mem_flatMap.mp v
  obtain ⟨k,b,rfl⟩ := List.mem_map.mp a
  have t := List.mem_map_of_mem (f:=fun k => adapt (look labels i j k)) b
  rw [lampTable] at t
  change adapt (look labels i j k) ∈ _
  rcases List.mem_append.mp t with g|g
  · rcases List.mem_append.mp g with w|w
    · apply List.mem_append_left
      apply List.mem_append_right
      simp only [List.mem_cons,List.not_mem_nil,or_false] at w
      rcases w with w|w|w <;> rw [w] <;> exact included (by decide)
    apply List.mem_append_right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with w|w <;> rw [w] <;> exact included (by decide)
  obtain ⟨u,c,d⟩ := List.mem_map.mp g
  have w : ∀ i ∈ lightOrder.drop 2, i < levels.length := by decide
  exact List.mem_append_right _ (d ▸ included (s:=Palette.light) (i:=i) (j:=j) (w _ c))

end
end Galleries
