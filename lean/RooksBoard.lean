import RooksStream
import RooksStairs
import ColorRooks

namespace Rooks
open Classical
noncomputable section

set_option maxRecDepth 4096

abbrev Offer := ULift.{4} (Nat × Nat)
def opening : Desk Offer := ⟨2,fun w => start w.down.1 w.down.2⟩

theorem initialLeft : item opening upper (fun w => ULift.up.{3} w.down.1) 12 :=
  item.up inSmall up03 (names.read ⟨0,by decide,fun _ => rfl⟩)

theorem initialRight : item opening upper (fun w => ULift.up.{3} w.down.2) 12 :=
  item.up inSmall up03 (names.read ⟨1,by decide,fun _ => rfl⟩)

def cost := 256+128*Harmonics.limit+208

theorem charge {p k m} (u : Harmonics.bank p) (v : Cadence.returns p k)
    (s : Cadence.firstCommon k m) :
    ∃ g ∈ stock 2 cost, ∀ i j, win g (start i j) ↔ Cadence.quota k m ≤ i+j := by
  let a := fun _ : Offer => Type 2
  have l := opening.overOld a
  have q := queryPrice u (Y:=fun t : Sigma a => t.2) (opening.point a)
    (item.pull initialLeft l) (item.pull initialRight l)
  have t := query.some (P:=fun w Y => Cadence.testAt Y p w.down.1 w.down.2)
    (baseSpace2 opening) q
  obtain ⟨g,h,b⟩ := t.showNow
  exact ⟨g,h,fun i j => (b (ULift.up (i,j))).trans (Cadence.costed v s i j)⟩

theorem dimensions : checks.length = 63 ∧ rounds = 992436543 ∧ cost = 1363408 := by decide

theorem enough : cost ≤ rounds := by decide

theorem land {d g} (u : g ∈ stock 2 cost) (a : ∀ i j, win g (start i j) ↔ d ≤ i+j) :
    d+1 ≤ auction := by
  have grow : ∀ n, cost ≤ n → g ∈ stock 2 n := by
    intro n r
    induction r with
    | refl => exact u
    | step _ ih =>
      rw [stock]
      exact List.mem_append_left _ (List.mem_append_left _ ih)
  exact staircase (g:=fun i j => win g (start i j))
    (l:=challenges) (List.mem_map.mpr ⟨g,grow _ enough,rfl⟩) a

theorem size :
    ∃ k m, Harmonics.demand ≤ k+m ∧ Cadence.quota k m+1 ≤ auction := by
  obtain ⟨p,k,m,h,r,s,d⟩ := Cadence.offsets
  obtain ⟨g,b,c⟩ := charge h r s
  exact ⟨k,m,d,land b c⟩

end
end Rooks
