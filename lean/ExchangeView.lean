import ExchangeTray

namespace Exchanges
open Classical
noncomputable section

open Parity (Key probes observations raised Stereo Sample)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev ordinary :=
  both [10,18,16,24,12,14,26,20,22] ++ both [11,19,17,25,13,15,27,21,23] ++
  both [0,2,1,5,6,7,8]

abbrev higher := both [12,14,13,17,18,19,20] ++ both [0,4,3,7,1,2,8,5,6]

theorem direct.{i} (s : Sample → Stereo.{i}) (p : Drawer → Parcel.{i})
    (e : ∀ t b, s (packet t) b = part (p (t b)))
    (f : Item.{i} → Key) (g : Item.{i+1} → Key) :
    includes (probes (observations f (fun a => g (jot a)) (fun x => g (jot x))) 50 s)
      (sectionView p (survey (post ∘ f) (post ∘ g)) 34) := by
  apply indexSet ordinary
  · decide
  change _ = List.map (pick _) ordinary
  have q (t) : s (packet t) = fun b => part (p (t b)) := funext (e _)
  simp only [probes,List.map_map,Function.comp_def]
  unfold lens
  simp only [q]
  rfl

theorem raisedView.{i,j} (s : Sample → Stereo.{i}) (p : Drawer → Parcel.{i})
    (e : ∀ t b, s (packet t) b = part (p (t b)))
    (f : Item.{max i j} → Key) (g : Item.{max i j+1} → Key) :
    includes (probes (raised.{i,j} f (fun a => g (jot a))) 32 s)
      (sectionView p (upstairs.{i,j} (post ∘ f) (post ∘ g)) 22) := by
  apply indexSet higher
  · decide
  have q (t) : s (packet t) = fun b => part (p (t b)) := funext (e _)
  simp only [probes,List.map_map,Function.comp_def]
  unfold lens
  simp only [q]
  rfl

end
end Exchanges
