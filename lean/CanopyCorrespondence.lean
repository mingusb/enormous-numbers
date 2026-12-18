import CanopyTile

namespace Canopy.Bridge
open Classical Galleries
noncomputable section

def echo (g : Tap) (i j : Bool) (x : Site) :=
  receive (g (pickPort x i) (pickPort x j))

def sampled (s : List Swatch) (l : List Tap) :=
  ∀ f ∈ s, ∃ g ∈ l, ∃ i j, (fun x => f (palette x)) = echo g i j

def atIndex (l : List Tap) (k : Nat) := l[k]?.getD (fun _ _ => number 0)

theorem atIndex_mem {l : List Tap} {k : Nat} (h : k < l.length) : atIndex l k ∈ l := by
  rw [atIndex,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem includeOne {s l} (a : sampled s l) (b : l ∈ panelSensors) :
    sampled s panelSensors.flatten := by
  intro f e
  obtain ⟨g,w,h⟩ := a f e
  exact ⟨g,List.mem_flatten.mpr ⟨l,b,w⟩,h⟩

theorem add {s t l} (a : sampled s l) (b : sampled t l) : sampled (s++t) l := by
  intro f e
  exact (List.mem_append.mp e).elim (a _) (b _)

universe u
variable {A : Type u}

theorem listed {r : Palette → Duo A} {s : List (Tool A)} {l : List Tap}
    (ks : List Nat) (bounds : ∀ k ∈ ks, k < l.length)
    (reads : ∀ i j, s.map (fun g (x : Site) => g (r (palette x) i) (r (palette x) j)) =
      ks.map (fun k => echo (atIndex l k) i j)) :
    sampled (options r s) l := by
  intro f e
  obtain ⟨g,u,t⟩ := List.mem_flatMap.mp e
  obtain ⟨i,_,v⟩ := List.mem_flatMap.mp t
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
  have a := List.mem_map_of_mem
    (f:=fun z (x : Site) => z (r (palette x) i) (r (palette x) j)) u
  rw [reads] at a
  obtain ⟨k,m,h⟩ := List.mem_map.mp a
  exact ⟨_,atIndex_mem (bounds k m),i,j,h.symm⟩

end
end Canopy.Bridge
