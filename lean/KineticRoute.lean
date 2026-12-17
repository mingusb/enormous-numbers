import KineticGraphs

namespace Kinetic
noncomputable section

universe u v w
def Routed {ι : Sort u} (e : ι → Signal) {α : Sort v} [Code α]
    (f : ι → α) (n : Nat) := Trace e (fun i => send (f i)) n

def Area (α : Sort v) [Code α] (n : Nat) :=
  Trace (fun _ : Unit => digit 0) (fun _ => field α) n

def Built {α : Sort v} [Code α] (x : α) (n : Nat) :=
  Routed (fun _ : Unit => digit 0) (fun _ => x) n

variable {ι : Sort u} {e : ι → Signal} {α : Sort v} {β : Sort w}
    [Code α] [Code β] {x y : ι → α} {t : α} {n m : Nat}

theorem constWire {s : Signal} (h : Trace (fun _ : Unit => digit 0) (fun _ => s) n)
    (e : ι → Signal) : Trace e (fun _ => s) (n+1) :=
  (Trace.zero _).after (h.pull (fun _ => ()))

theorem Area.trace (h : Area α n) (e : ι → Signal) :
    Trace e (fun _ => field α) (n+1) := constWire h e

theorem Built.here (h : Built t n) (e : ι → Signal) :
    Routed e (fun _ => t) (n+1) := constWire h e

theorem Routed.trace (h : Routed e x n) : Trace e (fun i => send (x i)) n := h

theorem Routed.eq (h : Routed e x n) (a : ∀ i, x i = y i) : Routed e y n := by
  rw [← funext a]
  exact h

theorem Routed.grow (h : Routed e x n) (a : n ≤ m) : Routed e x m := h.trace.grow a
theorem Area.grow (h : Area α n) (a : n ≤ m) : Area α m := Trace.grow h a
theorem Built.grow (h : Built t n) (a : n ≤ m) : Built t m := Routed.grow h a

theorem Area.nat : Area Nat 0 := Trace.nats _
theorem Area.prop : Area Prop 16 := Trace.booleans _
theorem Area.type : Area Type 0 := Trace.allLabels _

abbrev consE (e : ι → Signal) (α : Sort v) [Code α] :=
  line e (fun _ => α)

theorem Routed.var (e : ι → Signal) (α : Sort v) [Code α] :
    Routed (consE e α) (fun i => i.2) 1 := Trace.var _ _

theorem Routed.wk (h : Routed e x n) (β : Sort w) [Code β] :
    Routed (consE e β) (fun i => x i.1) (n+2) := h.trace.wk _

theorem Routed.nat (k : Nat) (e : ι → Signal) : Routed e (fun _ => k) k :=
  Trace.digit _ _

theorem Routed.is (h : Routed e x n) (g : Routed e y m) :
    Routed e (fun i => x i = y i) (n+m+1) :=
  (h.trace.measure g.trace).iff fun _ => inject

theorem Routed.tells {p : ι → Prop} (h : Routed e p n) : Tells e p n := h
theorem Tells.routed {p : ι → Prop} (h : Tells e p n) : Routed e p n := h

variable [Sized α]
theorem Area.arr (h : Area α n) (g : Area β m) [Sized β] : Area (α → β) (3*n+(m+1)+35) :=
  Trace.fiber (A:=fun _ => α) (B:=fun _ _ => β) h (g.trace _)

theorem Routed.ap {f : ι → α → β} (h : Routed e f n) (g : Routed e x m) :
    Routed e (fun i => f i (x i)) (n+m+1) :=
  Trace.call (A:=fun _ => α) (B:=fun _ _ => β) (f:=f) (x:=x) h g

theorem Routed.abs {f : ι → α → β} (a : Area α n)
    (g : Routed (consE e α) (fun z => f z.1 z.2) m) :
    Routed e f (n+1+m+1) :=
  Trace.abs (A:=fun _ => α) (B:=fun _ _ => β) (f:=f) (a.trace _) g

theorem Routed.all {p : ι → α → Prop} (a : Area α n)
    (g : Routed (consE e α) (fun z => p z.1 z.2) m) :
    Routed e (fun i => ∀ x, p i x) ((n+1+m+1)+(n+1+1+1)+1) :=
  Tells.collapse (P:=p) (a.trace _) g

theorem Routed.some {p : ι → α → Prop} (a : Area α n)
    (g : Routed (consE e α) (fun z => p z.1 z.2) m) :
    Routed e (fun i => ∃ x, p i x) ((n+1+(m+1)+1)+(n+1+1+1)+2) :=
  Tells.witness (P:=p) (a.trace _) g

theorem Routed.lam {g : PSigma (fun _ : ι => α) → β} (a : Area α n)
    (h : Routed (consE e α) g m) :
    Routed e (fun i x => g ⟨i,x⟩) (n+1+m+1) :=
  Routed.abs (f:=fun i x => g ⟨i,x⟩) a h

theorem Routed.every {g : PSigma (fun _ : ι => α) → Prop} (a : Area α n)
    (h : Routed (consE e α) g m) :
    Routed e (fun i => ∀ x, g ⟨i,x⟩) ((n+1+m+1)+(n+1+1+1)+1) :=
  Routed.all (p:=fun i x => g ⟨i,x⟩) a h

theorem Routed.any {g : PSigma (fun _ : ι => α) → Prop} (a : Area α n)
    (h : Routed (consE e α) g m) :
    Routed e (fun i => ∃ x, g ⟨i,x⟩) ((n+1+(m+1)+1)+(n+1+1+1)+2) :=
  Routed.some (p:=fun i x => g ⟨i,x⟩) a h

end
end Kinetic
