import GalleryPost

namespace Galleries
open Classical
noncomputable section

open Exchanges (Drawer Lens scans Letter)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def adapt (f : Lens) : Swatch := fun x => draw (f (recover x))

def represents (l : List Lens) (s : List Swatch) :=
  ∀ f ∈ l, adapt f ∈ s

theorem represents.add {l m s t} (a : represents l s) (b : represents m t) :
    represents (l++m) (s++t) := by
  intro f w
  rcases List.mem_append.mp w with e|e
  · exact List.mem_append_left _ (a _ e)
  exact List.mem_append_right _ (b _ e)

universe u
variable {A : Type u}

def look (r : Drawer → Drawer → List Letter) (i j : Bool) (n : Nat) : Lens :=
  fun t => ((r (t i) (t j))[n]?).getD (Exchanges.address 0)

def pick (s : Palette → Duo A) (tools : List (Tool A)) (i j : Bool) (k : Nat) : Swatch :=
  fun t => ((tools[k]?).getD (fun _ _ => grey 0)) (s t i) (s t j)

theorem included {s : Palette → Duo A} {tools : List (Tool A)} {i j k}
    (h : k < tools.length) : pick s tools i j k ∈ options s tools := by
  have b (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  exact List.mem_flatMap.mpr ⟨_,List.getElem_mem h,List.mem_flatMap.mpr
    ⟨i,b i,List.mem_map.mpr ⟨j,b j,by funext t;simp [pick,h]⟩⟩⟩

theorem decode {r n} {s : Palette → Duo A} {tools : List (Tool A)} (indices : List Nat)
    (w : ∀ a ∈ indices, a < tools.length)
    (e : ∀ i j, (List.range n).map (fun k => adapt (look r i j k)) =
      indices.map (pick s tools i j)) :
    represents (scans r n) (options s tools) := by
  intro f h
  obtain ⟨i,_,v⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,a⟩ := List.mem_flatMap.mp v
  obtain ⟨k,b,rfl⟩ := List.mem_map.mp a
  have t := List.mem_map_of_mem (f:=fun k => adapt (look r i j k)) b
  rw [e] at t
  obtain ⟨u,c,d⟩ := List.mem_map.mp t
  exact d ▸ included (s:=s) (i:=i) (j:=j) (w _ c)

end
end Galleries
