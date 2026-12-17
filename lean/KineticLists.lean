import KineticFourth

namespace Kinetic
open Classical
noncomputable section
universe u

theorem apart {s t n} : pair s t ≠ digit n := fun h => same.mp h
theorem apart' {s t n} : digit n ≠ pair s t := fun h => apart h.symm

def chainCode {α : Type} (f : α → Signal) : List α → Signal
  | [] => digit 0
  | a :: b => pair (f a) (chainCode f b)

theorem chainInj {α : Type} {f : α → Signal} {l r : List α}
    (h : ∀ a ∈ l, ∀ b, f a = f b → a = b) (q : chainCode f l = chainCode f r) : l = r := by
  induction l generalizing r with
  | nil => cases r with
    | nil => rfl
    | cons => exact False.elim (apart' q)
  | cons a l ih => cases r with
    | nil => exact False.elim (apart q)
    | cons b r =>
      have p := pairEq.mp q
      rw [h a List.mem_cons_self b p.1,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) p.2]

instance {α : Type} [Code α] : Code (List α) :=
  ⟨chainCode send,fun q => chainInj (fun _ _ _ r => Code.exact r) q⟩

def chains (a : Signal) (s : Signal) : Prop :=
  ∀ w, has w (digit 0) → (∀ x y, has a x → has w y → has w (pair x y)) → has w s

def listSet (a : Signal) := port (chains a)

theorem listsAre {α : Type} [Code α] (x : Signal) :
    chains (field α) x ↔ ∃ l : List α, send l = x := by
  constructor
  · intro h
    apply getField (α:=List α)
    apply h
    · exact sent ([] : List α)
    intro a b u v
    obtain ⟨y,rfl⟩ := getField u
    obtain ⟨ys,rfl⟩ := getField v
    exact sent (y::ys)
  rintro ⟨l,rfl⟩ w b q
  induction l with
  | nil => exact b
  | cons a l ih => exact q _ _ (sent a) ih

theorem lists (α : Type) [Code α] : listSet (field α) = field (List α) :=
  congrArg port (funext fun s => propext (listsAre s))

variable {ι : Sort u} {e x : ι → Signal} {A : ι → Type}
  [ca : ∀ i, Code (A i)] {n m : Nat}

theorem Trace.chains (h : Trace e x n) :
    Trace e (fun i => listSet (x i)) (n+128) := by
  let s := Trace.input e
  let w := Trace.input (extend e)
  let a := Trace.input (extend (extend e))
  let b := Trace.input (extend (extend (extend e)))
  have v := (h.relay.relay.relay.relay.inside a.relay).ifThen
    ((w.relay.relay.inside b).ifThen (w.relay.relay.inside (a.relay.pair b)))
  have q := (w.inside (Trace.zero _)).ifThen
    (v.forallWire.forallWire.ifThen (w.inside s.relay))
  exact q.forallWire.toPort.grow (by omega)

theorem Zone.list (h : Zone e A n) : Zone e (fun i => List (A i)) (n+128) :=
  h.wire.chains.eq (fun _ => lists _)

theorem Live.nil (_h : Zone e A n) :
    Live e (fun i => ([] : List (A i))) 0 := Trace.zero e

theorem Live.cons (h : Zone e A n) : Live e (fun i => @List.cons (A i)) (2*n+160) := by
  have z := h.list.down h
  have q : Live (line (line e A) (fun i => List (A i.1)))
      (fun j => j.1.2 :: j.2) 5 := (h.here.down z).wire.pair z.here.wire
  have t := h.lam (z.lam q)
  exact t.bump (by omega)

end
end Kinetic
