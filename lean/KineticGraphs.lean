import KineticSwitch

namespace Kinetic
open Classical
noncomputable section

universe u v w
variable {ι : Sort u} {e : ι → Signal} {A : ι → Sort v}
  [ca : ∀ i, Code (A i)] [sa : ∀ i, Sized (A i)] {n m k : Nat}

def assembled (α : Sort v) [Code α] (b : α → Signal) (s : Signal) : Prop :=
  s = graph (fun x : α => look s (send x)) ∧ ∀ x, has (b x) (look s (send x))

theorem fullGraph {α : Sort v} {β : α → Sort w} [Code α] [Sized α] [∀ a, Code (β a)]
    [∀ a, Sized (β a)] :
    port (assembled α (fun x => field (β x))) = field (∀ x, β x) := by
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨e,h⟩
    let f (x) := choose (getField (h x))
    refine ⟨f,?_⟩
    exact (congrArg graph (funext (fun x => choose_spec (getField (h x))))).trans e.symm
  rintro ⟨f,rfl⟩
  refine ⟨congrArg graph (funext fun a => (readApp f a).symm),?_⟩
  intro x
  rw [readApp]
  exact sent _

theorem Trace.fiber {B : (i : ι) → A i → Sort w} [∀ i a, Code (B i a)]
    [∀ i a, Sized (B i a)]
    (h : Trace e (fun i => field (A i)) n)
    (b : Trace (line e A) (fun z => field (B z.1 z.2)) m) :
    Trace e (fun i => field (∀ x, B i x)) (3*n+m+35) := by
  let D := fun z : PSigma (fun _ : ι => Signal) => A z.1
  let l := Trace.input e
  have x := (l.wk D).observe (Trace.var (extend e) D)
  have a := l.measure (Trace.tabulate (f:=fun z j => look z.2 (send j)) h.relay x)
  have s := (Trace.source (line (extend e) D)).l.l.pair (Trace.var (extend e) D)
  have t := s.eq (y:=fun z => line e A ⟨z.1.1,z.2⟩)
    (fun _ => by unfold line extend; rw [leftPair,leftPair])
  have u := t.after (b.pull (fun z : PSigma D => ⟨z.1.1,z.2⟩))
  have v := Tells.collapse (P:=fun z j => has (field (B z.1 j)) (look z.2 (send j)))
    h.relay (u.inside x)
  have w := Tells.port (P:=fun i => assembled (A i) (fun j => field (B i j))) (a.both v)
  exact (w.eq fun _ => fullGraph).grow (by omega)

end
end Kinetic
