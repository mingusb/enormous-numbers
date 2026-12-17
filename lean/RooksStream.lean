import RooksWoven
import HarmonicsPrice

/-! The game interpreter can query the output of each clock-driven
connection, including its existential quantification over carriers. -/
namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

abbrev ClockCard := ULift.{3} Nat
abbrev BitCard := ULift.{3} Bool
abbrev FlagCard := ULift.{3} Prop
abbrev Signal := ClockCard → BitCard

def packed (p : Nat → Bool) : Signal := fun i => ULift.up (p i.down)

theorem bitCode {s : I → Bool} (d : query e (fun i => s i = true) n) :
    item e upper (fun i => ULift.up.{3} (s i)) (n+43) := by
  apply calcAt.later
  · apply item.byGraph (highBool e)
    apply ((item.test inUpper (e.point _) (highBit _)).iff (d.pull (e.overOld _))).change
    intro i
    cases i with
    | mk i v =>
      cases v with
      | up v => cases v <;> cases h : s i <;> simp
  omega

theorem signalAt {p : Nat → Bool} (d : Harmonics.bank p) {r : I → ClockCard}
    (v : item e upper r 0) :
    query e (fun i => p (r i).down = true) (256+128*Harmonics.limit+25) := by
  obtain ⟨g,m,rfl⟩ := d
  let a := fun _ : I => Type 2
  have z := allBoxes Harmonics.limit _ m
  have u := z.go (e.over a) (fun i => i.2) (fun i => r i.1)
    (e.point a) (item.pull v (e.overOld a))
  apply query.later
  · apply (query.some (P:=fun i Y => (g Y (r i)).down) (baseSpace2 e) (truth u)).change
    intro i
    simp [Harmonics.output]
  decide

theorem signal {p : Nat → Bool} (d : Harmonics.bank p) (e : Desk I) :
    item e upper (fun _ => packed p) (256+128*Harmonics.limit+128) := by
  apply calcAt.later
  · exact item.lambda (g:=fun _ => packed p) (highNat e) (highBool e)
      (bitCode (s:=fun i : (Σ _ : I, ClockCard) => p i.2.down) (signalAt d (e.point _)))
  decide

def priceBox : Box :=
  ⟨time,.map (.map time bit) (.map time (.map time flag)),fun Y _ b i j =>
    ULift.up (Cadence.testAt Y (fun n => (b (ULift.up n)).down) i.down j.down)⟩

theorem priceReady : priceBox ∈ Harmonics.rack 3150 :=
  Harmonics.Gate.cad_testAt Harmonics.desk Harmonics.Form.num

theorem queryPrice {p : Nat → Bool} (u : Harmonics.bank p) {Y : I → Type 2} (d : label e large Y 0)
    {i j : I → ClockCard} (a : item e upper i 12) (b : item e upper j 12) :
    query e (fun t => Cadence.testAt (Y t) p (i t).down (j t).down)
      (256+128*Harmonics.limit+192) := by
  have c := (allBoxes 3150 priceBox priceReady).go.atValue
    (fun _ => ULift.up 0) d (highZero e)
  have t := label.map inUpper (highNat e) (highProp e)
  have r := item.apply inUpper c (signal u e) (label.map inUpper (highNat e) t)
  have s := item.apply inUpper r a t
  have z := item.apply inUpper s b (highProp e)
  exact (truth z).later (by decide)

end
end Rooks
