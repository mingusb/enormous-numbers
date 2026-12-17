import KineticStages

/-! Channels with fields and values that can depend on the input. -/
namespace Kinetic
open Classical
noncomputable section
universe u

def Zone {ι : Sort u} (e : ι → Signal) (A : ι → Type) [∀ i, Code (A i)] (n : Nat) :=
  Trace e (fun i => field (A i)) n
def Live {ι : Sort u} (e : ι → Signal) {A : ι → Type} [∀ i, Code (A i)]
    (a : (i : ι) → A i) (n : Nat) := Trace e (fun i => send (a i)) n

variable {ι : Sort u} {e : ι → Signal} {A B : ι → Type}
  [ca : ∀ i, Code (A i)] [cb : ∀ i, Code (B i)] {k n m : Nat}
  {a b : ∀ i, A i} {f : ∀ i, A i → B i}

theorem Zone.wire (h : Zone e A n) : Trace e (fun i => field (A i)) n := h
theorem Live.wire (h : Live e a n) : Trace e (fun i => send (a i)) n := h
theorem Zone.bump (h : Zone e A n) (q : n ≤ m) : Zone e A m := h.wire.grow q
theorem Live.bump (h : Live e a n) (q : n ≤ m) : Live e a m := h.wire.grow q
theorem Live.congr (h : Live e a n) (q : ∀ i, a i = b i) : Live e b n := by
  rw [← funext q]; exact h

theorem Live.routed {α : Type} [Code α] {x : ι → α} (h : Live e x n) : Routed e x n := h
theorem Routed.live {α : Type} [Code α] {x : ι → α} (h : Routed e x n) : Live e x n := h
theorem Area.localize {α : Type} [Code α] (h : Area α n) (e : ι → Signal) :
    Zone e (fun _ => α) (n+1) := h.trace e
theorem Built.localize {α : Type} [Code α] {x : α} (h : Built x n) (e : ι → Signal) :
    Live e (fun _ => x) (n+1) := h.here e

theorem Zone.down (h : Zone e A n) (_b : Zone e B m) :
    Zone (line e B) (fun i => A i.1) (n+2) := h.wire.wk B
theorem Live.down (h : Live e a n) (_b : Zone e B m) :
    Live (line e B) (fun i => a i.1) (n+2) := h.wire.wk B
theorem Zone.here (_h : Zone e A n) :
    Live (line e A) (fun i => i.2) 1 := Trace.var _ _
theorem Zone.arr (h : Zone e A n) (g : Zone e B m) :
    Zone e (fun i => A i → B i) (3*n+(m+2)+35) :=
  Trace.fiber (A:=A) (B:=fun i _ => B i) h (g.wire.wk _)
theorem Zone.pi {D : PSigma A → Type} [∀ t, Code (D t)]
    (h : Zone e A n) (g : Zone (line e A) D m) :
    Zone e (fun i => ∀ x, D ⟨i,x⟩) (3*n+m+35) :=
  Trace.fiber (A:=A) (B:=fun i x => D ⟨i,x⟩) h g

theorem Live.ap (h : Live e f n) (g : Live e a m) :
    Live e (fun i => f i (a i)) (n+m+1) :=
  Trace.call (A:=A) (B:=fun i _ => B i) (f:=f) (x:=a) h g

theorem Live.call {D : (i : ι) → A i → Type} [∀ i x, Code (D i x)]
    {f : (i : ι) → (x : A i) → D i x} (h : Live e f n) (g : Live e a m) :
    Live e (fun i => f i (a i)) (n+m+1) :=
  Trace.call (A:=A) (B:=D) (f:=f) (x:=a) h g

theorem Zone.lam {D : PSigma A → Type} [∀ t, Code (D t)] {g : ∀ t, D t}
    (h : Zone e A n) (b : Live (line e A) g m) :
    Live e (fun i x => g ⟨i,x⟩) (n+m+1) :=
  Trace.abs (A:=A) (B:=fun i x => D ⟨i,x⟩) (f:=fun i x => g ⟨i,x⟩) h b

theorem Zone.every {g : PSigma A → Prop} (h : Zone e A n) (b : Live (line e A) g m) :
    Live e (fun i => ∀ x, g ⟨i,x⟩) ((n+m+1)+(n+1+1)+1) :=
  Tells.collapse (A:=A) (P:=fun i x => g ⟨i,x⟩) h b

theorem Zone.any {g : PSigma A → Prop} (h : Zone e A n) (b : Live (line e A) g m) :
    Live e (fun i => ∃ x, g ⟨i,x⟩) ((n+(m+1)+1)+(n+1+1)+2) :=
  Tells.witness (A:=A) (P:=fun i x => g ⟨i,x⟩) h b

variable {p q : ι → Prop}

theorem Live.is (h : Live e a n) (g : Live e b m) :
    Live e (fun i => a i = b i) (n+m+1) :=
  (h.wire.measure g.wire).iff fun _ => inject
theorem Live.succ {a : ι → Nat} (h : Live e a n) :
    Live e (fun i => Nat.succ (a i)) (n+1) := h.routed.succ
theorem Live.nat (k : Nat) (e : ι → Signal) :
    Live e (fun _ => k) k := Routed.nat k e
theorem Live.yes (e : ι → Signal) : Live e (fun _ => True) 1 := Routed.yes e
theorem Live.no (e : ι → Signal) : Live e (fun _ => False) 2 := Routed.no e
theorem Live.and (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i ∧ q i) (n+m+5) := x.routed.and y.routed
theorem Live.or (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i ∨ q i) (n+m+8) := x.routed.or y.routed
theorem Live.imp (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i → q i) (n+m+9) := x.routed.imp y.routed
theorem Live.iff (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i ↔ q i) (n+m+1) := x.routed.iff y.routed
theorem Live.neg (x : Live e p n) :
    Live e (fun i => ¬p i) (n+1) := x.routed.neg
theorem Live.ite [∀ i, Decidable (p i)] (x : Live e p k) (h : Live e a n) (g : Live e b m) :
    Live e (fun i => if p i then a i else b i) ((n+m)+2*k+33) :=
  ((Trace.switch x.routed.tells h.wire g.wire).eq
    (y:=fun i => send (if p i then a i else b i)) (fun _ => by split <;> rfl)).grow (by omega)

theorem Live.solve {r : ∀ i, A i → Prop} (h : Live e r n)
    (q : ∀ i x, r i x ↔ a i = x) : Live e a (n+8) := by
  let z := (h.wire.relay.observe (Trace.input e)).on
  apply Tells.pick (x:=fun i => send (a i)) (P:=fun i s => on (look (send (r i)) s)) z
  intro i w
  rw [lookTrue (r i)]
  constructor
  · rintro ⟨b,rfl,u⟩
    exact congrArg send ((q i b).mp u)
  intro u
  exact ⟨a i,u,(q i _).mpr rfl⟩

end
end Kinetic
