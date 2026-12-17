import GalleryTools

/-! The two tables are indexed differently. Check the entire change
of coordinates, including the order of the two profiles. -/

namespace Galleries
open Classical
noncomputable section

open Exchanges (Drawer Parcel Item sectionView survey upstairs)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

abbrev toneIds := [0,3,4,1,2,9,10,6,5,7,11,8]
abbrev mediaIds := [0,2,1,5,3,4,7,8,9,6]
abbrev dyesOrder := mediaIds.map (24+·) ++ toneIds.flatMap (fun i => [i,12+i])
abbrev glazeOrder := toneIds ++ mediaIds.map (12+·)

theorem basic.{u} (s : Palette → Duo Filter.{u}) (p : Drawer → Parcel.{u})
    (e : ∀ t i, p (recover t i) = back (s t i))
    (a : Item.{u} → Exchanges.Letter) (b : Item.{u+1} → Exchanges.Letter) :
    represents (sectionView p (survey a b) 34)
      (options s (dyes (draw ∘ a) (draw ∘ b))) := by
  apply decode dyesOrder
  · change ∀ i ∈ dyesOrder, i < 34
    decide
  intro i j
  unfold adapt look
  simp only [e]
  rfl

theorem coat.{u,v} (s : Palette → Duo Filter.{u}) (p : Drawer → Parcel.{u})
    (e : ∀ t i, p (recover t i) = back (s t i))
    (a : Item.{max u v} → Exchanges.Letter) (b : Item.{max u v+1} → Exchanges.Letter) :
    represents (sectionView p (upstairs.{u,v} a b) 22)
      (options s (glazing.{u,v} (draw ∘ a) (draw ∘ b))) := by
  apply decode glazeOrder
  · change ∀ i ∈ glazeOrder, i < 22
    decide
  intro i j
  unfold adapt look
  simp only [e]
  rfl

end
end Galleries
