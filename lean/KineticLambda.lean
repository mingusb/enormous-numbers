import KineticCodes

namespace Kinetic
noncomputable section

universe u v w

variable {ι : Sort u} {e : ι → Signal} {A : ι → Sort v}
  [ca : ∀ i, Code (A i)] [sa : ∀ i, Sized (A i)] {n m : Nat}

abbrev line (e : ι → Signal) (A : ι → Sort v) [∀ i, Code (A i)] (t : PSigma A) :=
  pair (e t.1) (send t.2)

theorem Trace.call {B : (i : ι) → A i → Sort w} [∀ i a, Code (B i a)]
    {f : ∀ i a, B i a} {x : ∀ i, A i}
    (h : Trace e (fun i => send (f i)) n) (g : Trace e (fun i => send (x i)) m) :
    Trace e (fun i => send (f i (x i))) (n+m+1) :=
  (h.observe g).eq (fun _ => readApp _ _)

theorem Trace.tabulate {f : ∀ i, A i → Signal}
    (h : Trace e (fun i => field (A i)) n)
    (g : Trace (line e A) (fun z => f z.1 z.2) m) :
    Trace e (fun i => graph (f i)) (n+m+1) := by
  obtain ⟨r,a,b⟩ := h
  obtain ⟨s,c,d⟩ := g
  refine ⟨_,joinWire (H:=parallel) (by simp [binary]) a c,?_⟩
  intro i
  rw [parallel,b]
  unfold tensor graph spread
  apply congrArg port
  funext w
  apply propext
  constructor
  · rintro ⟨x,b,rfl⟩
    obtain ⟨j,rfl⟩ := getField b
    exact ⟨j,congrArg _ (d ⟨i,j⟩).symm⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,sent j,congrArg _ (d ⟨i,j⟩)⟩

theorem Trace.abs {B : (i : ι) → A i → Sort w} [∀ i a, Code (B i a)]
    {f : ∀ i a, B i a}
    (h : Trace e (fun i => field (A i)) n)
    (g : Trace (line e A) (fun z => send (f z.1 z.2)) m) :
    Trace e (fun i => send (f i)) (n+m+1) :=
  Trace.tabulate (f:=fun i a => send (f i a)) h g

theorem Trace.wk {x : ι → Signal}
    (g : Trace e x n) (A : ι → Sort v) [∀ i, Code (A i)] :
    Trace (line e A) (fun z => x z.1) (n+2) :=
  (g.pull fun z : PSigma A => z.1).prev

theorem Trace.var (e : ι → Signal) (A : ι → Sort v) [∀ i, Code (A i)] :
    Trace (line e A) (fun z => send z.2) 1 := Trace.top

theorem Tells.collapse {P : (i : ι) → A i → Prop}
    (h : Trace e (fun i => field (A i)) n)
    (g : Tells (line e A) (fun z => P z.1 z.2) m) :
    Tells e (fun i => ∀ x, P i x) ((n+m+1)+(n+1+1)+1) := by
  apply (Trace.tabulate (f:=fun i a => flag (P i a)) h g.lit |>.measure
    (Trace.tabulate (f:=fun _ _ => digit 1) h (Trace.one _))).iff
  intro i
  constructor
  · intro a x
    have q := congrArg (fun s => look s (send x)) a
    rw [readGraph,readGraph] at q
    exact (onFlag _).mp q
  intro a
  exact congrArg graph (funext (fun x => (onFlag _).mpr (a x)))

theorem Tells.witness {P : (i : ι) → A i → Prop}
    (h : Trace e (fun i => field (A i)) n)
    (g : Tells (line e A) (fun z => P z.1 z.2) m) :
    Tells e (fun i => ∃ x, P i x) ((n+(m+1)+1)+(n+1+1)+2) :=
  (Tells.collapse (P:=fun i a => ¬P i a) h g.neg).neg.iff (fun _ => by simp)

end
end Kinetic
