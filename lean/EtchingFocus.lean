import EtchingClock
import ColorSensitivity
import CensusSampleProof
import CensusCover

namespace Etching
open Census Kinetic
noncomputable section

def focus {M} (s : Frame M) := s.tick (s.tick (s.tick 64))

def reaches (M : Type 2) (n : Nat) :=
  ∃ (d : Nat → M) (t : Type → M) (u : Element → M)
    (j : M → M → M) (b : (M → Prop) → M),
    grades d t u j b ∧ separated d t u j b ∧ generated d t u j b ∧
    focus ⟨d,t,u,j,b⟩ = n

theorem focusEq {M} {s : Frame M} (a : Fits s) :
    focus s = pulse (pulse capacitor) := by
  rw [focus,← a.sameTick,← a.sameTick,← a.sameTick]
  rfl

theorem identifies (n) : (∃ M, reaches M n) ↔ pulse (pulse capacitor) = n := by
  constructor
  · rintro ⟨M,d,t,u,p,b,h,j,v,f⟩
    have a : Fits ⟨d,t,u,p,b⟩ := ⟨h,j,v⟩
    exact (focusEq a).symm.trans f
  rintro rfl
  exact ⟨_,canonical.dig,canonical.tag,canonical.elt,canonical.join,canonical.set,
    canonicalGrades,canonicalSeparation,canonicalGenerated,focusEq canonicalFits⟩

end
end Etching
