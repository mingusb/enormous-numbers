import KineticLambda

namespace Kinetic
open Classical
noncomputable section

universe u v w
variable {ι : Sort u} {e x y : ι → Signal} {n m k : Nat}

theorem Trace.on (t : Trace e x n) :
    Tells e (fun i => Kinetic.on (x i)) (n+2) := t.measure (Trace.one e)

theorem Trace.relay (t : Trace e x n) :
    Trace (extend e) (fun z => x z.1) (n+2) :=
  (t.pull PSigma.fst).prev

theorem Trace.input (e : ι → Signal) : Trace (extend e) (fun z => z.2) 1 := Trace.top

theorem Tells.relay {p} (t : Tells e p n) :
    Tells (extend e) (fun z => p z.1) (n+2) := t.lit.relay

theorem Tells.wk {p} (t : Tells e p n) (A : ι → Sort v) [∀ i, Code (A i)] :
    Tells (line e A) (fun z => p z.1) (n+2) := t.lit.wk A

theorem Tells.pick {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n)
    (h : ∀ i t, P i t ↔ x i = t) : Trace e x (n+2) := by
  apply (Tells.port a).only.eq
  intro i
  apply unique
  intro y
  have q : Kinetic.port (P i) = bank (fun _ : ULift.{1} Unit => x i) :=
    portOn (fun t => (h i t).trans ⟨fun b => ⟨⟨()⟩,b⟩,fun ⟨_,b⟩ => b⟩)
  rw [q,inBank]
  exact ⟨fun ⟨_,b⟩ => b,fun h => ⟨⟨()⟩,h⟩⟩

theorem Trace.switch {p : ι → Prop} [∀ i, Decidable (p i)] (a : Tells e p k)
    (b : Trace e x n) (c : Trace e y m) :
    Trace e (fun i => if p i then x i else y i) ((k+n)+(k+m)+33) := by
  let q := Trace.input e
  have d := (a.relay.both (b.relay.measure q)).any (a.neg.relay.both (c.relay.measure q))
  exact (Tells.pick (P:=fun i t => p i ∧ x i = t ∨ ¬p i ∧ y i = t) d
    (x:=fun i => if p i then x i else y i) (fun i t => by split <;> grind)).grow (by omega)

theorem Trace.nats (e : ι → Signal) : Trace e (fun _ => field Nat) 0 := by
  rw [nums]
  exact Trace.orig (f:=fun _ => numbers) (by simp [starts]) e

theorem Trace.allLabels (e : ι → Signal) : Trace e (fun _ => field Type) 0 := by
  rw [tags]
  exact Trace.orig (f:=fun _ => labels) (by simp [starts]) e

theorem Trace.cells {A : ι → Type} (a : Trace e (fun i => tag (A i)) n) :
    Trace e (fun i => @field (A i) (asToken (A i))) (n+1) :=
  ((a.after (Trace.orig (f:=tokens) (by simp [starts]) _)).eq
    (fun _ => (labeled _).symm)).grow (by omega)

theorem Trace.succ {x : ι → Nat} (a : Trace e (fun i => digit (x i)) n) :
    Trace e (fun i => digit (x i+1)) (n+1) :=
  ((a.after (Trace.orig (f:=step) (by simp [starts]) _)).eq
    (fun _ => by rw [step,valueDigit])).grow (by omega)

theorem Trace.digit (a : Nat) (e : ι → Signal) : Trace e (fun _ => Kinetic.digit a) a := by
  induction a with
  | zero => exact Trace.zero _
  | succ a ih => exact Trace.succ ih

theorem Trace.booleans (e : ι → Signal) : Trace e (fun _ => field Prop) 16 := by
  have a := ((Trace.zero _).measure (Trace.input e)).any ((Trace.one _).measure (Trace.input e))
  apply ((Tells.port (P:=fun _ x => Kinetic.digit 0 = x ∨ Kinetic.digit 1 = x) a).eq ?_).grow (by omega)
  intro i
  unfold field spread
  apply congrArg port
  funext t
  apply propext
  constructor
  · rintro (rfl|rfl)
    · exact ⟨False,show flag False = _ by simp [flag]⟩
    · exact ⟨True,show flag True = _ by simp [flag]⟩
  rintro ⟨p,rfl⟩
  change _ = flag p ∨ _ = flag p
  unfold flag
  split <;> simp

end
end Kinetic
