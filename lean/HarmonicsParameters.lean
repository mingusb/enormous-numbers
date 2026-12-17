import CensusVictory
import HarmonicsPrimitives

namespace Harmonics
open Classical Etching
noncomputable section
universe u v
variable {I : Sorts.{u}} [Pass I] {e : Desk I} {s : ∀ M, I M → Frame M}

/-- The five parameter maps can all be read from the present tuple. -/
structure Coordinates (e : Desk I) (s : ∀ M, I M → Frame M) : Prop where
  dig : Gate (F:=wires (fixedAt Nat) varying) e (fun M i => (s M i).dig) 12
  tag : Gate (F:=wires (fixedAt Type) varying) e (fun M i => (s M i).tag) 12
  elt : Gate (F:=wires (fixedAt Point.{0}) varying) e (fun M i => (s M i).elt) 12
  join : Gate (F:=wires varying (wires varying varying)) e (fun M i => (s M i).join) 12
  set : Gate (F:=wires (wires varying (fixedAt Prop)) varying) e (fun M i => (s M i).set) 12

theorem Coordinates.pack {d t u j b} {n₁ n₂ n₃ n₄ n₅}
    (hd : Gate (F:=wires (fixedAt Nat) varying) e d n₁)
    (ht : Gate (F:=wires (fixedAt Type) varying) e t n₂)
    (hu : Gate (F:=wires (fixedAt Point.{0}) varying) e u n₃)
    (hj : Gate (F:=wires varying (wires varying varying)) e j n₄)
    (hb : Gate (F:=wires (wires varying (fixedAt Prop)) varying) e b n₅)
    (l : n₁ ≤ 12 ∧ n₂ ≤ 12 ∧ n₃ ≤ 12 ∧ n₄ ≤ 12 ∧ n₅ ≤ 12) :
    Coordinates e (fun M i => ⟨d M i,t M i,u M i,j M i,b M i⟩) :=
  ⟨hd.grow l.1,ht.grow l.2.1,hu.grow l.2.2.1,hj.grow l.2.2.2.1,hb.grow l.2.2.2.2⟩

theorem Form.fix {F : Sorts.{v}} [Pass F] {n} (a : Form F n) (b : n ≤ 16) :
    Form F 16 := a.grow b

end
end Harmonics
