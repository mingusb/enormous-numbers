import TicketsWindow
import TicketsDelay

namespace Tickets
open Classical
noncomputable section

open TreeColors
attribute [local irreducible] Bindery.catalogues schedule

theorem highFile : ∃ j, Bindery.listed Bindery.catalogues j ∧ ninetyEighthEntry ≤ (j+1)*(j+1) := by
  obtain ⟨n,u⟩ := Bindery.cutoff Bindery.catalogues
  induction n with
  | zero =>
    have a : ninetyEighthEntry ≤ 0*0 := Bindery.upper u
    have b := ninetyEighthLarge
    omega
  | succ n ih =>
    by_cases a : Bindery.listed Bindery.catalogues n
    · exact ⟨n,a,Bindery.upper u⟩
    apply ih
    intro i h
    have e := u i h
    have k : i ≠ n := by rintro rfl;exact a h
    omega

def area (j : Nat) := (j+1)*(j+1)

theorem horizon {f : Nat → Nat} (u : Spectrum.binary (fun i j => i ≤ f (area j))) :
    ∃ m, ninetyEighthEntry ≤ m ∧ f m < supply schedule := by
  obtain ⟨j,⟨c,w,⟨k,a⟩,e⟩,b⟩ := highFile
  obtain ⟨q,d⟩ := Distances.finiteRange (fun z => f (area z)) k
  let lamp : Beacon := fun i => ¬ ∃ z, i ≤ f (area z) ∧ c z
  have bright : lamp q := by
    rintro ⟨z,r,g⟩
    exact absurd r (Nat.not_le_of_lt (d z (a z g)))
  have h := (firstFlash bright).1
  have cold : f (area j) < delay lamp :=
    Nat.lt_of_not_ge fun y => h ⟨j,y,e⟩
  exact ⟨area j,b,Nat.lt_of_lt_of_le cold (available (broadcast u w))⟩

end
end Tickets
