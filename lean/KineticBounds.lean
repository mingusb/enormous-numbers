import KineticZones

namespace Kinetic
open Classical
noncomputable section
universe u

variable {ι : Sort u} {e : ι → Signal} {A : ι → Type}
  [ca : ∀ i, Code (A i)] {n m : Nat}

abbrev Zone.plus (_h : Zone e A n) := line e A

theorem Live.close {α : Type} [Code α] {x : α}
    (h : Live (fun _ : Unit => digit 0) (fun _ => x) n) :
    Built x n := h

theorem Zone.close {α : Type} [Code α]
    (h : Zone (fun _ : Unit => digit 0) (fun _ => α) n) :
    Area α n := h

theorem Live.unsend {a : ∀ i, A i} {s : ι → Signal} (h : Trace e s n)
    (p : ∀ i, s i = send (a i)) : Live e a n := h.eq p
theorem Zone.unsend {s : ι → Signal} (h : Trace e s n)
    (p : ∀ i, s i = field (A i)) : Zone e A n := h.eq p

instance (d : Nat) : Code (Fin d) where
  send i := digit i.val
  exact e := Fin.ext (digitEq.mp e)

theorem Live.finval {d : ι → Nat} {a : ∀ i, Fin (d i)}
    (h : Live e a n) : Live e (fun i => (a i).val) n := h

theorem Live.bounded {d : ι → Nat} (h : Live e d n) :
    Zone e (fun i => Fin (d i)) (n+5000) := by
  let a := Area.nat.localize e
  let z := ((Built.lt.localize a.plus).ap a.here).ap (h.down a)
  let p := (a.lam z).wire
  let t := (p.relay.observe (Trace.input e)).on
  apply Zone.bump ((t.toPort).eq ?_)
  · omega
  intro i
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  change on (look (send (fun j : Nat => j < d i)) s) ↔ ∃ j : Fin (d i), send j = s
  rw [lookTrue (fun j : Nat => j < d i)]
  exact ⟨fun ⟨j,u,v⟩ => ⟨⟨j,v⟩,u⟩,fun ⟨j,u⟩ => ⟨j.val,u,j.isLt⟩⟩

end
end Kinetic
