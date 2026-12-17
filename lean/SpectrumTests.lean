import HarmonicsSpectrum

namespace Spectrum
open Classical
noncomputable section

open Rooks
open Harmonics (Jack)
open Harmonics.Jack

def binary (p : Nat → Nat → Prop) :=
  ∃ g ∈ stock 2 rounds, ∀ i j, win g (start i j) ↔ p i j

def relay (P : Type 2 → Nat → Nat → Prop) : Harmonics.Box :=
  ⟨time,.map time (.map time flag),fun Y _ i j => ULift.up (P Y i.down j.down)⟩

theorem fromBox (P : Type 2 → Nat → Nat → Prop) (h : relay P ∈ Harmonics.rack 3100)
    (p : Nat → Nat → Prop) (w : ∀ i j, (∃ Y, P Y i j) ↔ p i j) : binary p := by
  let a := fun _ : Offer => Type 2
  let e := opening.over a
  have l := opening.overOld a
  have c := (allBoxes 3100 _ h).go.atValue (Y:=fun y : Sigma a => y.2)
    (fun _ => ULift.up 0) (opening.point a) (highZero e)
  have t := label.map inUpper (highNat e) (highProp e)
  have s := item.apply inUpper c (item.pull initialLeft l) t
  have z := item.apply inUpper s (item.pull initialRight l) (highProp e)
  have b := truth z
  have v := query.some (P:=fun (w : Offer) (Y : Type 2) => P Y w.down.1 w.down.2) (baseSpace2 opening) b
  obtain ⟨g,d,b⟩ := v.showNow.later (r:=rounds) (by decide)
  exact ⟨g,d,fun i j => (b (ULift.up (i,j))).trans (w i j)⟩

theorem orderGame : binary Nat.le := by
  apply fromBox (fun _ => Nat.le)
  · exact (Harmonics.Gate.l_le Harmonics.desk Harmonics.Form.num).grow (m:=3100) (by decide)
  intro i j
  exact ⟨fun h => h.choose_spec,fun h => ⟨PUnit,h⟩⟩

theorem ceilingGame : binary (fun i j => i ≤ ceiling (j+1)) :=
  fromBox below (Harmonics.Gate.sp_below Harmonics.desk Harmonics.Form.num) _ matchesCeiling

end
end Spectrum
