import CanopyDictionary

namespace Canopy.Bridge
open Classical Galleries
noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def staticIds : List Nat := [1,2,0,4,3,8,9,7,6,5,11,13,15,10,12,14].map (24+·)
def arithmeticIds : List Nat := [5,6,7,8,9,10,11,12,2,4,15,13,16,18]

theorem fixed : sampled (standards.map (fun a _ => a)) localSensors := by
  have e : standards.map (fun t (_ : Site) => t) =
      staticIds.map (fun k => echo (atIndex localSensors k) false false) := rfl
  intro f h
  obtain ⟨t,w,rfl⟩ := List.mem_map.mp h
  have b := List.mem_map_of_mem (f:=fun t (_ : Site) => t) w
  rw [e] at b
  obtain ⟨k,a,u⟩ := List.mem_map.mp b
  have l : ∀ j ∈ staticIds, j < 40 := by decide
  exact ⟨_,atIndex_mem (l k a),false,false,u.symm⟩

theorem firstSensors : sampled primary localSensors := by
  apply add
  · apply add fixed
    apply listed [0,1]
    · change ∀ k ∈ [0,1], k < 40
      decide
    intro i j
    rfl
  apply listed arithmeticIds
  · change ∀ k ∈ arithmeticIds, k < 40
    decide
  intro i j
  rfl

end
end Canopy.Bridge
