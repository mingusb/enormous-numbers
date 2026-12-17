import CensusClock

/-! The shattering test fits in the available panel. Neither the
witness nor its size is an input to the panel. -/
namespace Census
open Etching
noncomputable section

def experiment (M : Type 2) (z : Tape) := ∃ n, reaches M n ∧ paired n z

theorem testFits : Screen empty experiment 2560 := by
  let e := empty.with (constant Nat)
  let v := e.with (constant Nat)
  have n := Domain.num.last empty
  have i := Domain.num.last e
  have h := (Visible.l_reaches e).ap n
  have b := ((Visible.l_lt v).ap i).ap (n.under Domain.num)
  have d := ((Visible.l_mul v).ap (Visible.nat 2 v)).ap i
  have g := Domain.num.some (b.and (d.bit.and d.succ.bit))
  exact (Domain.num.some (h.and g)).screen.grow (by decide)

open Kinetic

theorem response : panel (paired (pulse (pulse capacitor))) := by
  obtain ⟨q,t,w⟩ := testFits
  refine ⟨q,climb t (by decide),?_⟩
  funext z
  apply propext
  change paired _ z ↔ ∃ M, q M (empty.tape M z) (empty.line M z)
  simp only [w,experiment]
  constructor
  · intro a
    obtain ⟨M,b⟩ := (identifies _).mpr rfl
    exact ⟨M,_,b,a⟩
  rintro ⟨M,n,u,a⟩
  rw [(identifies n).mp ⟨M,u⟩]
  exact a

theorem exactCapacity :
    shattered panel capacity ∧ ∀ n, shattered panel n → n ≤ capacity :=
  attained finitePanel (completeSample response)

theorem containsClock : pulse (pulse capacitor) ≤ capacity :=
  dimensionAtLeast finitePanel response

end
end Census
