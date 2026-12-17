import TicketsBatch

namespace Tickets
open Classical
noncomputable section

open Bindery (file)
open Axis
attribute [local irreducible] Bindery.depth Locks.budget

def work := 3*Bindery.depth+4

theorem capacity {n m} (w : n + 5 ≤ 2*m) : 3*2^n+4+9+4+1 ≤ 4^m := by
  have e : 0 < 2^n := Nat.pow_pos (by decide)
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) w
  rw [Nat.pow_add,Nat.pow_mul] at h
  change 2^n * 32 ≤ 4^m at h
  omega

set_option exponentiation.threshold 12000 in
theorem space : work + 9 + 4 + 1 ≤ height := by
  rw [work,height,cardsSize,Bindery.depth,Bindery.seedSize]
  exact capacity (n:=7228) (m:=109^2) (by decide)

def watch (q : Locks.Gate) (P : Bindery.Catalogue) (s : Cell) :=
  ∃ i j, read (s north) = file i ∧ q i j ∧ P j

theorem window {q P} (u : Spectrum.binary q) (a : P ∈ Bindery.catalogues) :
    lit (watch q P) (work+9+4) := by
  obtain ⟨cost,b,rfl⟩ := List.mem_map.mp a
  have h := express (Bindery.lookup u .a .b) outer arrangement
  have k : 3*(2*Locks.budget+2)+4 ≤ work := by
    have z := Bindery.room
    unfold work
    omega
  apply detect
  intro s t e
  rintro ⟨i,j,v,p,l⟩
  obtain ⟨y,d,m,r⟩ := e.copy (file j)
  have acts := (d _ (h.raise k)).mp
    ⟨i,j,by simp [project,outer,batchFixed,v],by simp [project,outer,batch,fill],p⟩
  obtain ⟨a,z,f,g,w⟩ := acts
  change read (y north) = file a at f
  change read (y east) = file z at g
  have matching := translation b inner rear _ _ (d.less (show 3*Bindery.depth ≤ work from by
    unfold work;omega))
  rw [batchView,r,g] at matching
  exact ⟨a,z,m ▸ f,w,matching.symm.trans l⟩

theorem broadcast {q P} (u : Spectrum.binary q) (a : P ∈ Bindery.catalogues) :
    (fun i => ¬ ∃ j, q i j ∧ P j) ∈ schedule := by
  refine List.mem_map.mpr ⟨_,(window u a).neg.raise space,?_⟩
  funext i
  apply propext
  apply not_congr
  constructor
  · rintro ⟨x,j,v,w,t⟩
    change read (numeral i) = file x at v
    rw [readNumber] at v
    exact ⟨j,Bindery.fileOne v ▸ w,t⟩
  rintro ⟨j,w,t⟩
  exact ⟨i,j,readNumber i,w,t⟩

end
end Tickets
