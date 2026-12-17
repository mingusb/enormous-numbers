import CaucusProfiles

namespace Caucus
open Classical
noncomputable section

open Tickets.Axis
open Bindery (file)
open Tickets (read height)
attribute [local irreducible] rounds Tickets.height Bindery.depth Locks.budget

theorem fieldCount : fields.length = 363 := by
  simp only [fields,catalogA,catalogB,catalogC,catalogD,publicFields,lens,List.length_map,
    List.length_append,List.length_range,List.length_cons,List.length_nil]

theorem sizePower {k m : Nat} (h : 2*k+4 ≤ m) : 2*4^k+4 ≤ 2^m := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [Nat.pow_add,Nat.pow_mul] at a
  change 4^k*16 ≤ 2^m at a
  have b : 0 < 4^k := Nat.pow_pos (by decide)
  omega

theorem room : 2*height+4 ≤ rounds := by
  rw [rounds,fieldCount,Tickets.height,Tickets.cardsSize]
  apply sizePower
  decide

def affirm (g : Locks.Gate) (s : Profile) :=
  ∃ i j, read (unfoldPath (s none)) = file i ∧
    read (unfoldPath (s (group north))) = file j ∧ g i j

theorem matching {g} (h : Spectrum.binary g) : ballot (2*height) (affirm g) := by
  have q := Tickets.express (Bindery.lookup h .a .b) Tickets.outer Tickets.arrangement
  have b : 3*(2*Locks.budget+2)+4 ≤ height := by
    have a := Bindery.room
    have z := Tickets.space
    unfold Tickets.work at z
    omega
  exact simulation (q.raise b) window windowLayout

theorem result {t : Profile} {g : Locks.Gate} {i j : Nat}
    (a : t none = mark i) (b : ∀ x, t (group x) = mark j) :
    affirm g t ↔ g i j := by
  unfold affirm
  rw [a,b,readNumber,readNumber,Tickets.readNumber,Tickets.readNumber]
  constructor
  · rintro ⟨u,v,e,k,h⟩
    rw [Bindery.fileOne e,Bindery.fileOne k]
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem ballot.rule {n} {p q r : Vote}
    (a : ballot n p) (b : ballot n q) (c : ballot n r) :
    ballot (n+3) (fun s => p s → q s → r s) := by
  have v : ∀ x ∈ [(fun t => ¬p t),(fun t => ¬q t),r], ballot (n+1) x := by
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact a.against
    · exact b.against
    exact c.retain
  have z := rejection _ (fun f : Vote => f) v
  exact z.against.same fun _ => by simp

end
end Caucus
