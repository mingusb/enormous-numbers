import ExchangeView

namespace Exchanges
open Classical
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev stems : List Place :=
  [(false,0),(false,2),(false,5),(false,13),(false,3),(false,4),(false,12),(true,12),
   (false,6),(false,7),(false,10),(true,10),(false,11),(true,11),
   (false,8),(true,8),(false,9),(true,9)]

abbrev tags : List Nat := [4,3,2,1,0,5,8,6,7,9,13,14,15,10,11,12]

def const (i : Nat) : Lens := fun _ => (fixed[i]?).getD (address 0)

theorem constAt {i} (h : i < fixed.length) : const i ∈ fixed.map (fun p _ => p) := by
  refine List.mem_map.mpr ⟨_,List.getElem_mem h,?_⟩
  funext t
  simp [const,h]

theorem roots : includes (Parity.probes Parity.basis 34 id)
    (fixed.map (fun p _ => p) ++ scans labels 16) := by
  have a : (Parity.probes Parity.basis 34 id).map lens =
      stems.map (pick labels) ++ tags.map const := by
    change (fun t : Tray => post (send (t false).id)) ::
      (fun t : Tray => post (send (t true).id)) ::
      ((List.range 34).drop 2).map (fun i => lens (fun s =>
        ((Parity.basis s)[i]?).getD (Parity.natKey 0))) = _
    simp only [receive]
    rfl
  intro f b
  have t := List.mem_map_of_mem (f:=lens) b
  rw [a] at t
  rcases List.mem_append.mp t with u|u
  · have h : ∀ p ∈ stems, p.2 < 16 := by decide
    obtain ⟨p,k,v⟩ := List.mem_map.mp u
    rw [← v]
    exact List.mem_append_right _ (picked (h _ k))
  have h : ∀ i ∈ tags, i < fixed.length := by decide
  obtain ⟨i,k,v⟩ := List.mem_map.mp u
  rw [← v]
  exact List.mem_append_left _ (constAt (h _ k))

end
end Exchanges
