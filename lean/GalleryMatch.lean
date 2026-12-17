import GalleryRoots

namespace Galleries
open Classical
noncomputable section

open Exchanges (Drawer lo mid high top last)
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

theorem everyLens : represents Exchanges.lenses swatches :=
  (((((((((((((allPrimary.add
    (basic Palette.matte Drawer.first (fun _ _ => rfl) lo mid)).add
    (basic Palette.silk Drawer.second (fun _ _ => rfl) mid high)).add
    (basic Palette.satin Drawer.third (fun _ _ => rfl) high top)).add
    (basic Palette.gloss Drawer.fourth (fun _ _ => rfl) top last)).add
    (coat.{0,0} Palette.matte Drawer.first (fun _ _ => rfl) lo mid)).add
    (coat.{0,1} Palette.matte Drawer.first (fun _ _ => rfl) mid high)).add
    (coat.{1,1} Palette.silk Drawer.second (fun _ _ => rfl) mid high)).add
    (coat.{0,2} Palette.matte Drawer.first (fun _ _ => rfl) high top)).add
    (coat.{1,2} Palette.silk Drawer.second (fun _ _ => rfl) high top)).add
    (coat.{2,2} Palette.satin Drawer.third (fun _ _ => rfl) high top)).add
    (coat.{0,3} Palette.matte Drawer.first (fun _ _ => rfl) top last)).add
    (coat.{1,3} Palette.silk Drawer.second (fun _ _ => rfl) top last)).add
    (coat.{2,3} Palette.satin Drawer.third (fun _ _ => rfl) top last)).add
    (coat.{3,3} Palette.gloss Drawer.fourth (fun _ _ => rfl) top last)

end
end Galleries
