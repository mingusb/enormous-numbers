import CanopyInstruments

namespace Canopy.Bridge
open Galleries
noncomputable section
attribute [local irreducible] instruments panelSensors backgrounds swatches depth

variable {w : Nat} {x y x' y' : Site}

theorem matching (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y')
    (i : Space) {f} (p : f ∈ swatches) :
    matchAt i f (readSite x) (readSite y) ↔ matchAt i f (readSite x') (readSite y') := by
  obtain ⟨g,e,j,k,v⟩ := allSensors f p
  have z := detects h (tapped (fitsPin a i) (fitsBit a j) (fitsBit a k) e)
  change receive (x.channel _) = f (palette y) ↔ receive (x'.channel _) = f (palette y')
  rw [congrFun v y,congrFun v y',echo,echo,faithful,faithful]
  exact z

theorem basic (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y')
    {f} (p : f ∈ backgrounds) :
    f (readSite x) (readSite y) ↔ f (readSite x') (readSite y') := by
  unfold backgrounds at p
  rcases List.mem_cons.mp p with rfl|p
  · exact calibrated a h
  rcases List.mem_cons.mp p with rfl|p
  · exact readings_match a h
  obtain ⟨i,_,b⟩ := List.mem_flatMap.mp p
  rcases List.mem_append.mp b with t|u
  · rcases List.mem_append.mp t with r|s
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp r
      have z := detects h (plain (fitsPin a i) (fitsPin a j))
      exact faithful.trans (z.trans faithful.symm)
    obtain ⟨j,_,z⟩ := List.mem_flatMap.mp s
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp z
    have e := detects h (linked (fitsPin a i) (fitsPin a j) (fitsPin a k))
    exact faithful.trans (e.trans faithful.symm)
  obtain ⟨g,good,rfl⟩ := List.mem_map.mp u
  exact matching a h i good

end
end Canopy.Bridge
