import KineticReactor

namespace Kinetic
open Classical
noncomputable section
universe u

def optional {A : Type} [Code A] : Option A → Signal
  | none => digit 0
  | some a => pair (send a) (digit 0)

instance {A : Type} [Code A] : Code (Option A) where
  send := optional
  exact := by
    intro x y p
    cases x <;> cases y
    · rfl
    · exact False.elim (apart' p)
    · exact False.elim (apart p)
    exact congrArg some (Code.exact (pairEq.mp p).1)

theorem optionalField (A : Type) [Code A] :
    port (fun s => s = digit 0 ∨ ∃ x, has (field A) x ∧ pair x (digit 0) = s) = field (Option A) := by
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro (rfl | ⟨x,h,rfl⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨a,rfl⟩ := getField (α:=A) h
    exact ⟨some a,rfl⟩
  rintro ⟨(_|a),rfl⟩
  · exact Or.inl rfl
  exact Or.inr ⟨_,sent a,rfl⟩

variable {ι : Sort u} {e : ι → Signal} {A : ι → Type}
  [ca : ∀ i, Code (A i)] {n : Nat}

theorem Zone.option (h : Zone e A n) : Zone e (fun i => Option (A i)) (n+55) := by
  let s := Trace.input e
  let x := Trace.input (extend e)
  have w := (h.wire.relay.relay.inside x).both ((x.pair (Trace.zero _)).measure s.relay)
  have r := (s.measure (Trace.zero _)).any w.existsWire
  exact (r.toPort.eq (y:=fun i => field (Option (A i))) (fun i => optionalField (A i))).grow (by omega)

theorem Live.none (_h : Zone e A n) : Live e (fun i => @Option.none (A i)) 0 := Trace.zero e
theorem Live.some (h : Zone e A n) : Live e (fun i => @Option.some (A i)) (n+5) := by
  have y : Live (line e A) (fun i => Option.some i.2) 2 := h.here.wire.pair (Trace.zero _)
  exact (h.lam y).bump (by omega)

theorem optionalRead {D : Type} [Code D] (x : Option D) (a : D) :
    (if send x = digit 0 then send a else left (send x)) = send (x.getD a) := by
  cases x with
  | none => exact ite_eq_left rfl
  | some b =>
    rw [ite_eq_right (show send (Option.some b) ≠ digit 0 from apart)]
    exact leftPair (send b) (digit 0)

theorem Live.getD (h : Zone e A n) : Live e (fun i => @Option.getD (A i)) (2*n+150) := by
  let z := h.option
  let t := h.down z
  let x := (z.here.down t).wire
  have r := Trace.switch (x.measure (Trace.zero _)) t.here.wire x.l
  have v : Live (line (line e (fun i => Option (A i))) (fun i => A i.1))
      (fun j => j.1.2.getD j.2) _ := r.eq (fun j => optionalRead j.1.2 j.2)
  exact (z.lam (t.lam v)).bump (by omega)

end
end Kinetic
