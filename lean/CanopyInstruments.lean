import CanopyChecks
import CanopyPanels

namespace Canopy.Bridge
open Galleries
noncomputable section
attribute [local irreducible] panelSensors backgrounds swatches depth

variable {w i j k : Nat} {x y x' y' : Site} {g : Gauge Site}

theorem inPanel (hi : i < w) (hj : j < w) (a : g ∈ inputs w i j) :
    g ∈ instruments w :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,a⟩⟩

theorem plain (hi : i < w) (hj : j < w) :
    (fun x y => x.channel i = y.channel j) ∈ instruments w :=
  inPanel hi hj (List.mem_append_left _ List.mem_cons_self)

theorem linked (hi : i < w) (hj : j < w) (hk : k < w) :
    (fun x y => x.channel i = tie (y.channel j) (y.channel k)) ∈ instruments w :=
  inPanel hi hj (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr hk,List.mem_cons_self⟩))

theorem pluggedIn (hi : i < w) (hj : j < w) :
    (fun x y => x.circuit i = y.circuit j) ∈ instruments w :=
  inPanel hi hj (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem resting (hi : i < w) :
    (fun x _ => x.circuit i = rest) ∈ instruments w :=
  inPanel hi hi (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem tapped {f : Tap} (hi : i < w) (hj : j < w) (hk : k < w)
    (a : f ∈ panelSensors.flatten) : test i j k f ∈ instruments w :=
  inPanel hi hj (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr hk,List.mem_cons_of_mem _ (List.mem_map_of_mem a)⟩))

theorem countTap : (fun x _ => number x.counter) ∈ panelSensors.flatten := by
  refine List.mem_flatten.mpr ⟨localSensors,?_,?_⟩
  · unfold panelSensors
    exact List.mem_cons_self
  exact List.getElem_mem (l:=localSensors) (n:=2) (by decide)

theorem fitsPin (a : 25 ≤ w) (i : Space) : i.val < w := Nat.lt_of_lt_of_le i.isLt a

theorem fitsBit (a : 25 ≤ w) (i : Bool) : i.toNat < w := by
  apply Nat.lt_of_lt_of_le _ a
  cases i <;> decide

theorem readings_match (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y') :
    palette x = palette y ↔ palette x' = palette y' := by
  rw [palette_eq,palette_eq]
  apply forall_congr'
  intro b
  have p := detects h (pluggedIn (fitsBit a b) (fitsBit a b))
  exact p

theorem detectsFixed {z : Site} {i : Nat} : readSite z = solid i ↔
    (∀ k : Space, z.channel k.val = number i) ∧ (∀ b, pickPort z b = rest) := by
  rw [← uniform]
  change (_,palette z) = (_,palette (station i)) ↔ _
  rw [Prod.mk.injEq,funext_iff,palette_eq]
  exact and_congr (forall_congr' fun _ => faithful) Iff.rfl

theorem calibrated (a : 25 ≤ w)
    (h : readout (instruments w) x y = readout (instruments w) x' y') :
    calibrate (readSite x) (readSite y) ↔ calibrate (readSite x') (readSite y') := by
  unfold calibrate
  rw [detectsFixed,detectsFixed]
  have p := fitsBit a false
  apply and_congr
  · apply forall_congr'
    intro i
    have e := detects (swapped h) (tapped (fitsPin a i) p p countTap)
    exact e
  apply forall_congr'
  intro b
  have e := detects (swapped h) (resting (fitsBit a b))
  exact e

end
end Canopy.Bridge
