import CaucusHouse

/-! Open the four roles used to read the old schedule. The fifth
role stays fixed at the voter who is being tested. -/
namespace Caucus
open Classical
noncomputable section

open Tickets (Beacon Lamp schedule height start)
attribute [local irreducible] rounds Tickets.height Tickets.schedule Tickets.supply

theorem quorum {g f} (b : Spectrum.binary g) (h : f ∈ schedule) :
    ∃ p, ballot rounds p ∧ ∀ i, p (delegate i) ↔ ∀ j, f j → g i j := by
  rw [Tickets.schedule] at h
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp h
  have u : ballot (2*height) (fun s => x (shrink group s)) :=
    simulation (n:=height) a group groupLayout
  have z := (ballot.rule (sameNumber.later (Nat.zero_le _)) u (matching b)).unanimous free
  refine ⟨_,z.later room,?_⟩
  intro i
  constructor
  · intro p j e
    obtain ⟨d,y⟩ := visit i j
    exact (result (t:=meeting i j) rfl y).mp
      (p _ d ⟨j,y⟩ (by rw [sameCell y];exact e))
  rintro p t d ⟨j,y⟩ e
  rw [sameCell y] at e
  exact (result (i:=i) (fixed d).symm y).mpr (p j e)

theorem reach {g m} (b : Spectrum.binary g)
    (l : ∀ i, i ≤ m → ∀ j, Tickets.supply schedule ≤ j → g i j)
    (v : ∃ k, ∀ i, g i (Tickets.supply schedule) → i ≤ k) :
    m < population := by
  have pos : 0 < Tickets.supply schedule := by
    obtain ⟨_,_,a⟩ := TreeColors.ninetyNinthTime
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) a
  obtain ⟨f,h,a,c⟩ := Tickets.longest pos
  obtain ⟨p,d,t⟩ := quorum b h
  obtain ⟨k,w⟩ := v
  exact interval d (fun i u => (t _).mpr fun j q => l i u j (c j q))
    (fun i u => w i ((t _).mp u _ a))

end
end Caucus
