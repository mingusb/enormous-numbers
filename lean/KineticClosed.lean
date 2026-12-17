import KineticCrown

namespace Kinetic
open Classical
noncomputable section

universe u
variable {ι : Sort u} {e x : ι → Signal} {p : PSigma (fun _ : ι => Signal) → Prop} {n m : Nat}

theorem Tells.forallWire (h : Tells (extend e) p n) :
    Tells e (fun i => ∀ s, p ⟨i,s⟩) (n+8) :=
  Tells.throughout (P:=fun i s => p ⟨i,s⟩) h
theorem Tells.existsWire (h : Tells (extend e) p n) :
    Tells e (fun i => ∃ s, p ⟨i,s⟩) (n+6) :=
  Tells.somewhere (P:=fun i s => p ⟨i,s⟩) h
theorem Tells.toPort (h : Tells (extend e) p n) :
    Trace e (fun i => Kinetic.port (fun s => p ⟨i,s⟩)) (n+1) :=
  Tells.port (P:=fun i s => p ⟨i,s⟩) h
theorem Trace.tap (t : Trace e x n) : Trace e (fun i => tokens (x i)) (n+1) :=
  (t.after (Trace.orig (f:=tokens) (by simp [starts]) _)).grow (by omega)
theorem Trace.labels (e : ι → Signal) : Trace e (fun _ => Kinetic.labels) 0 :=
  Trace.orig (f:=fun _ => Kinetic.labels) (by simp [starts]) e

theorem Tells.closedTest (t : Trace e x n) :
    Tells e (fun i => closed (x i)) (2*n+200) := by
  let A := Trace.input e
  let F := Trace.input (extend e)
  let j := Trace.input (extend (extend e))
  let i := Trace.input (extend (extend (extend (extend e))))
  have q := ((A.tap.relay.relay.inside j).ifThen
    (t.relay.relay.relay.inside (F.relay.observe j))).forallWire
  have r := ((A.tap.relay.relay.relay.relay.inside i).both
    ((F.relay.relay.relay.observe i).measure (Trace.input _).relay)).existsWire.toPort
  have v := ((j.measure r).ifThen (t.relay.relay.relay.inside j)).forallWire
  exact (((Trace.labels _ |>.inside A).ifThen
    (q.ifThen v).forallWire).forallWire).grow (by omega)

theorem Area.crown : Area Crown 600 := by
  unfold Area
  rw [crownField]
  let s := Trace.input (fun _ : Unit => digit 0)
  let w := Trace.input (extend (fun _ : Unit => digit 0))
  exact (((Tells.closedTest w).ifThen (w.inside s.relay)).forallWire.toPort).grow (by decide)

theorem Built.child : Built childOf 1220 := by
  apply Built.grow
  · apply Routed.abs Area.crown
    apply Routed.abs Area.crown
    exact ((Routed.var _ Crown).trace.inside (((Routed.var _ Crown).wk Crown).trace)).routed
  decide

end
end Kinetic
