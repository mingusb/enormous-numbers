import TicketsBasics

namespace Tickets
open Classical
noncomputable section

open Bindery (Energy)

theorem seedRead : observed Bindery.seed := by
  intro f u
  rcases List.mem_cons.mp u with rfl|v
  · exact fun _ _ _ _ _ => rfl
  exact ((((assigned.both level0).both level1).both level2).both level3) _ v

theorem translation {n} {f : Energy} (v : f ∈ Bindery.nest Bindery.seed n) :
    measured f (3*n) := by
  induction n generalizing f with
  | zero => exact seedRead _ v
  | succ n ih =>
    rw [Bindery.nest,Bindery.extend] at v
    rw [Nat.mul_succ]
    rcases List.mem_append.mp v with a|a
    · rcases List.mem_append.mp a with b|b
      · exact (ih b).increase (by omega)
      obtain ⟨i,_,m⟩ := List.mem_flatMap.mp b
      obtain ⟨t,q,rfl⟩ := List.mem_map.mp m
      exact (ih q).minimize i
    obtain ⟨p,b,r⟩ := List.mem_flatMap.mp a
    obtain ⟨q,c,w⟩ := List.mem_flatMap.mp r
    have z : 3*n ≤ 3*n+3 := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl
    · intro x l s t h
      rw [Bindery.add,Bindery.add,(ih b) x l s t (h.less z),(ih c) x l s t (h.less z)]
    intro x l s t h
    rw [Bindery.cut,Bindery.cut,(ih b) x l s t (h.less z),(ih c) x l s t (h.less z)]

def represents (P : Bindery.Setting → Prop) (n : Nat) :=
  ∀ p, layout p → lit (fun s => P (project p s)) n

theorem express {P n} (h : Bindery.drawn P n) : represents P (3*n+4) := by
  obtain ⟨e,a,b⟩ := h
  intro p v
  apply detect
  intro s t h q
  exact (b _).mp ((translation a p v s t h) ▸ (b _).mpr q)

theorem cardsSize : cards.length = 109 := by
  simp only [cards,initial,fixed,deck0,deck1,deck2,deck3,values,sky,List.length_map,
    List.length_cons,List.length_nil,List.length_append]

end
end Tickets
