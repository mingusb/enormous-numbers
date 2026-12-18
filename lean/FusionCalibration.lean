import FusionDecimal

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
/- Link the independent decimal estimate to the arrow scale used
throughout the collection. Every quantity here is comparison-only. -/
open Galleries TreeColors

def board := survey (instruments 32) (duration 32)

def traces (l : Panel Site) (x : Nat) :=
  (selections (cards l)).map fun c i =>
    readout l (station i) (station x) ∈ c

def index (x : Nat) := prime (traces board x) 0

attribute [local irreducible] board index traces depth backgrounds swatches Exchanges.rounds
  Nova.limit instruments duration survey Canopy.prime Summit.rank104

theorem rowTape {l : Panel Site} {x : Nat} {r : Nat → Prop}
    (a : ∀ i j, readout l (station i) (station x) = readout l (station j) (station x) →
      (r i ↔ r j)) : r ∈ traces l x := by
  let yes := fun t => decide (∃ i, readout l (station i) (station x) = t ∧ r i)
  unfold traces
  refine List.mem_map.mpr ⟨(cards l).filter yes,kept _ _,?_⟩
  funext i
  apply propext
  simp only [List.mem_filter,covered,true_and,yes,decide_eq_true_eq]
  exact ⟨fun ⟨j,e,p⟩ => (a j i e).mp p,fun p => ⟨i,rfl,p⟩⟩

theorem measuredRow (x : Nat) : (fun i => cover Nova.limit i x) ∈ traces board x := by
  have l : layers+1 ≤ duration 32 :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans enough
      (Nat.le_trans (Nat.le_add_right _ 2) (Canopy.Bridge.time (Nat.le_refl 32))))
  apply rowTape
  intro i j e
  rw [← answer (g:=cover Nova.limit) i x,← answer (g:=cover Nova.limit) j x]
  unfold board at e
  exact Canopy.Bridge.layers_match (w:=32) (by decide) ((printed Nova.authorized).pad l) e

theorem measuredIndex (x : Nat) : Nova.limit ((x+1)*(x+1)) < index x := by
  unfold index
  exact initialCharge (measuredRow x) ⟨_,Nat.not_succ_le_self _⟩ (fun _ e => e)

theorem exceedsRow {x} (a : 256 ≤ x) :
    2 ^ ArrowRows.step (Summit.count Summit.rank104) x < index x := by
  have v := Nat.le_trans (Nat.le_succ x) (Nat.le_mul_of_pos_left (x+1) (Nat.succ_pos x))
  have t : 2 ^ ArrowRows.step (Summit.count Summit.rank104) x < Nova.limit ((x+1)*(x+1)) := by
    unfold Summit.rank104
    exact Nova.measure ⟨a,v⟩
  exact Nat.lt_trans t (measuredIndex x)

end
end Fusion.Bridge
