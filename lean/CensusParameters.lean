import EtchingFocus

namespace Census
open Classical Etching
noncomputable section
universe u v
variable {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M}

/-- The five parameter maps can all be read from the present tuple. -/
structure Coordinates (e : Env I) (s : ∀ M, I M → Frame M) : Prop where
  dig : Visible (F:=arrows (constant Nat) points) e (fun M i => (s M i).dig) 8
  tag : Visible (F:=arrows (constant Type) points) e (fun M i => (s M i).tag) 8
  elt : Visible (F:=arrows (constant Element) points) e (fun M i => (s M i).elt) 8
  join : Visible (F:=arrows points (arrows points points)) e (fun M i => (s M i).join) 8
  set : Visible (F:=arrows (arrows points (constant Prop)) points) e (fun M i => (s M i).set) 8

theorem Coordinates.pack {d t u j b} {n₁ n₂ n₃ n₄ n₅}
    (hd : Visible (F:=arrows (constant Nat) points) e d n₁)
    (ht : Visible (F:=arrows (constant Type) points) e t n₂)
    (hu : Visible (F:=arrows (constant Element) points) e u n₃)
    (hj : Visible (F:=arrows points (arrows points points)) e j n₄)
    (hb : Visible (F:=arrows (arrows points (constant Prop)) points) e b n₅)
    (l : n₁ ≤ 8 ∧ n₂ ≤ 8 ∧ n₃ ≤ 8 ∧ n₄ ≤ 8 ∧ n₅ ≤ 8) :
    Coordinates e (fun M i => ⟨d M i,t M i,u M i,j M i,b M i⟩) :=
  ⟨hd.grow l.1,ht.grow l.2.1,hu.grow l.2.2.1,hj.grow l.2.2.2.1,hb.grow l.2.2.2.2⟩

theorem Domain.fix {F : Sorts.{v}} [Chart F] {n} (a : Domain F n) (b : n ≤ 16) :
    Domain F 16 := a.raise b

end
end Census
