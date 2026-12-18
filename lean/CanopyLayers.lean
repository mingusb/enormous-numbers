import CanopyMasks
import CanopyStarter

namespace Canopy.Bridge
open Galleries
noncomputable section
attribute [local irreducible] instruments panelSensors backgrounds swatches depth

def reads (l : Panel Site) (f : Plot Image) :=
  ∀ {x y x' y'}, readout l x y = readout l x' y' →
    (f (readSite x) (readSite y) ↔ f (readSite x') (readSite y'))

variable {l : Panel Site} {p q : Plot Image} {w d : Nat}

theorem closed {A : Art Image} (a : ∀ {f}, A f → reads l f)
    (e : mask A p) : reads l p := by
  induction e with
  | full => exact fun _ => Iff.rfl
  | base m => exact a m
  | flip _ h => exact fun s => h (swapped s)
  | stack _ _ h g => exact fun s => and_congr (h s) (g s)
  | invert _ h => exact fun s => not_congr (h s)

theorem factor (a : reads (survey l d) p) (b : reads (survey l d) q)
    {x y x' y'} (e : readout (survey l (d+1)) x y = readout (survey l (d+1)) x' y')
    (u : join p q (readSite x) (readSite y)) : join p q (readSite x') (readSite y') := by
  obtain ⟨z,r,s⟩ := u
  obtain ⟨t,c,g⟩ := betweenSites e (writeSite z)
  rw [← onto z] at r s
  exact ⟨_,(a c).mp r,(b g).mp s⟩

theorem layers_match (w₀ : 25 ≤ w) (t : printAt d p) :
    reads (survey (instruments w) d) p := by
  induction d generalizing p with
  | zero =>
    exact closed (fun e => fun h => basic w₀ h e) t
  | succ d ih =>
    refine closed ?_ t
    intro f e
    rcases e with v | ⟨r,s,x,y,rfl⟩
    · exact fun h => ih v (preserve h)
    exact fun h => ⟨factor (ih x) (ih y) h,factor (ih x) (ih y) h.symm⟩

theorem written (w₀ : 25 ≤ w) (t : printAt d p) (a : d ≤ duration w) :
    (fun i => p (solid i) (solid i)) ∈ spectrum w := by
  apply tape
  intro i j h
  exact layers_match w₀ (t.pad a) h

end
end Canopy.Bridge
