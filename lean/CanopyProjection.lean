import CanopySeats

/-! Restrict a diagram to its occupied rows. The last two
projections use the squared width of a row as the comparison input. -/

namespace Canopy.Bridge
open Galleries
noncomputable section

attribute [local irreducible] depth Exchanges.rounds backgrounds instruments duration swatches spectrum Nova.limit

def band := face fun x => ∃ j, x = solid j

def row (p : Plot Image) := meet band (join p band)

def launch (p : Plot Image) := join (pair (cover Nova.limit)) (row p)

variable {d k i : Nat} {p : Plot Image}

theorem slack {m n : Nat} (a : m+2 ≤ n) : m+1 ≤ n+1 := by omega

theorem printedRow (a : printAt d p) (t : layers + 2 ≤ d) :
    printAt (d+2) (launch p) := by
  have h : 1 ≤ d := Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_add_left _ _)) t
  have m := stripTest.pad h
  have v := (stripTest.pad (Nat.le_succ_of_le h)).take (a.via m)
  have e : layers+1 ≤ d+1 := slack t
  exact ((printed Nova.authorized).pad e).via v

theorem projected (i) : launch p (solid i) (solid i) ↔
    ∃ k, occurs p k ∧ i ≤ Nova.limit ((k+1)*(k+1)) := by
  constructor
  · rintro ⟨_,v,⟨k,rfl⟩,_,t,j,rfl⟩
    exact ⟨k,⟨j,t⟩,(answer (g:=cover Nova.limit) i k).mp v⟩
  rintro ⟨k,⟨j,b⟩,e⟩
  exact ⟨_,(answer i k).mpr e,⟨k,rfl⟩,_,b,j,rfl⟩

theorem terminates (a : available p) :
    ∃ m, ¬launch p (solid m) (solid m) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨m,b⟩ := Parity.ceil (fun k => Nova.limit ((k+1)*(k+1))) (List.range l)
  refine ⟨m,fun v => ?_⟩
  obtain ⟨k,q,e⟩ := (projected _).mp v
  exact Nat.not_le_of_lt (b k (List.mem_range.mpr (h k q))) e

theorem chargeAt {w : Nat} (h : 32 ≤ w) (t : printAt depth p)
    (a : available p) (v : occurs p k) :
    tower (Nova.limit ((k+1)*(k+1)) + 2) (spark ((spectrum w).length + w)) <
    prime (spectrum w) w := by
  have c := written (Nat.le_trans (by decide : 25 ≤ 32) h) (printedRow t enough) (time h)
  exact charge (m:=Nova.limit ((k+1)*(k+1))+1) c (terminates a)
    (fun i e => (projected i).mpr ⟨k,v,Nat.le_of_lt_succ e⟩) w

end
end Canopy.Bridge
