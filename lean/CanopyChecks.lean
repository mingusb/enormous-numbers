import CanopyBasicTaps

namespace Canopy.Bridge
open Galleries UnitPort
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem installed {k} {s} (h : k < panelSensors.length)
    (e : sampled s panelSensors[k]) : sampled s panelSensors.flatten :=
  includeOne e (List.getElem_mem h)

theorem allSensors : sampled swatches panelSensors.flatten := by
  unfold swatches
  refine add (add (add (add (add (add (add (add (add (add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact installed (k:=0) (by decide) (firstSensors)
  · exact installed (k:=1) (by decide) (raw.{0} Palette.matte low (fun _ _ => rfl) wire₀ wire₁)
  · exact installed (k:=6) (by decide) (raw.{1} Palette.silk middle (fun _ _ => rfl) wire₁ wire₂)
  · exact installed (k:=10) (by decide) (raw.{2} Palette.satin high (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=13) (by decide) (raw.{3} Palette.gloss top (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=2) (by decide) (via.{0,0} Palette.matte low (fun _ _ => rfl) wire₀ wire₁)
  · exact installed (k:=3) (by decide) (via.{0,1} Palette.matte low (fun _ _ => rfl) wire₁ wire₂)
  · exact installed (k:=7) (by decide) (via.{1,1} Palette.silk middle (fun _ _ => rfl) wire₁ wire₂)
  · exact installed (k:=4) (by decide) (via.{0,2} Palette.matte low (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=8) (by decide) (via.{1,2} Palette.silk middle (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=11) (by decide) (via.{2,2} Palette.satin high (fun _ _ => rfl) wire₂ wire₃)
  · exact installed (k:=5) (by decide) (via.{0,3} Palette.matte low (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=9) (by decide) (via.{1,3} Palette.silk middle (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=12) (by decide) (via.{2,3} Palette.satin high (fun _ _ => rfl) wire₃ wire₄)
  · exact installed (k:=14) (by decide) (via.{3,3} Palette.gloss top (fun _ _ => rfl) wire₃ wire₄)

end
end Canopy.Bridge
