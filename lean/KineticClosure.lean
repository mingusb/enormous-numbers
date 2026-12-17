import KineticRamsey

namespace Kinetic
open Classical
noncomputable section

universe u
theorem graphInj {x y : Nat → Signal} (e : graph x = graph y) (n) : x n = y n := by
  rw [← readGraph x n, e,readGraph y n]

def layerIn (w s : Signal) := assembled Nat (fun _ => w) s
theorem mappedIn {α : Type} [Code α] (f : Nat → α) (w : Signal)
    (p : ∀ x, has w (send (f x))) : layerIn w (send f) := by
  unfold layerIn assembled
  simp only [readApp]
  exact ⟨rfl,p⟩
theorem unmap {α : Type} [Code α] {s : Signal} (p : layerIn (field α) s) :
    ∃ f : Nat → α, send f = s := by
  let f (i : Nat) := choose (getField (α:=α) (p.2 i))
  exact ⟨f,(congrArg graph (funext (fun i : Nat => choose_spec (getField (α:=α) (p.2 i))))).trans p.1.symm⟩

theorem Trace.layer {ι : Sort u} {e x y : ι → Signal} {n m}
    (h : Trace e x n) (s : Trace e y m) :
    Tells e (fun i => layerIn (x i) (y i)) (n+3*m+100) := by
  let a := Area.nat.localize e
  have l := (s.wk (fun _ => Nat)).observe a.here.wire
  have f := Trace.tabulate (A:=fun _ => Nat) (f:=fun i k => look (y i) (send k)) a.wire l
  have t := Tells.collapse (A:=fun _ => Nat)
    (P:=fun i k => has (x i) (look (y i) (send k))) a.wire
    ((h.wk _).inside l)
  exact ((s.measure f).both t).grow (by omega)

theorem Area.closure {α : Type} [Code α] {P : Signal → Prop} {n}
    (b : P (field α)) (h : ∀ w, P w → ∀ x : α, has w (send x))
    (r : Tells id P n) : Area α (n+30) := by
  let e := fun _ : Unit => digit 0
  let V := PSigma (fun _ : Unit => Signal)
  let W := PSigma (fun _ : V => Signal)
  let s := Trace.input e
  let w := Trace.input (extend e)
  have v := w.after (r.lit.pull (fun i : W => i.2))
  have y := Tells.ifThen (p:=fun i : W => P i.2) v (w.inside s.relay)
  apply (y.forallWire.toPort.eq ?_).grow (by omega)
  intro i
  unfold field spread
  apply congrArg port
  funext t
  apply propext
  exact ⟨fun a => getField (α:=α) (a _ b),fun ⟨x,u⟩ w g => u ▸ h w g x⟩

end
end Kinetic
