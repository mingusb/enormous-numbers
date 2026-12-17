import ParitySampleMap

namespace Parity
open Classical
noncomputable section

open Caucus (lens account publicFields printHigh printed)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem counts : covers (lens account 12 (fun v => v)) (probes basis 34 (fun z => z)) :=
  rearrange [0,1,4,5,8,9,10,11,6,7,12,13] (by simp) rfl

theorem fixed : covers (publicFields.map (fun a _ => a)) (probes basis 34 (fun z => z)) :=
  rearrange [2,3,22,21,20,19,18,23,25,26,24,28,29,30,31,32,33] (by simp) rfl

theorem banks.{i} (C : Caucus.Form → Caucus.Page.{i}) (s : Sample → Stereo.{i})
    (e : ∀ x, C (decode x) = channel (s x)) (f : Data.{i} → Key) (g : Type i → Key)
    (d : Data.{i} → Key) :
    covers (lens (printed (realize ∘ f) (realize ∘ g) (realize ∘ d)) 31 C)
      (probes (observations f g d) 50 s) := by
  apply rearrange [0,9,1,2,7,3,4,5,6,15,38,45,39,46,41,48,40,47,36,43,37,
    18,27,19,20,25,21,22,23,24,33] (by simp)
  simp only [lens,List.map_map,Function.comp_def,e]
  rfl

theorem boost.{i,j} (C : Caucus.Form → Caucus.Page.{i}) (s : Sample → Stereo.{i})
    (e : ∀ x, C (decode x) = channel (s x))
    (f : Data.{max i j} → Key) (g : Type (max i j) → Key) :
    covers (lens (printHigh.{i,j} (realize ∘ f) (realize ∘ g)) 21 C)
      (probes (raised.{i,j} f g) 32 s) := by
  apply rearrange [14,23,15,16,21,17,18,19,20,29,2,9,3,10,5,12,4,11,0,7,1] (by simp)
  simp only [lens,List.map_map,Function.comp_def,e]
  rfl

end
end Parity
