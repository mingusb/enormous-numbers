import TicketsAll

namespace Tickets
open Classical
noncomputable section

open Bindery (Site Spin)
open Axis

def outer : Site → Axis
  | .a => north
  | .b => east
  | .c => south

def inner : Site → Axis
  | .a => east
  | .b => south
  | .c => west

theorem arrangement : layout outer := by
  intro i j
  cases i <;> cases j <;> simp [outer]

theorem rear : layout inner := by
  intro i j
  cases i <;> cases j <;> simp [inner]

def batch (s : Cell) (x : Spin) :=
  fill (fill (fill s east (write x)) south (write x)) west (write x)

theorem batchView (s x) : project inner (batch s x) = fun _ => x := by
  funext i
  cases i <;> simp [project,batch,fill,inner]

theorem batchFixed (s x) : batch s x north = s north := by simp [batch,fill]

theorem fillAligned (i x s) : aligned i s (fill s i x) := by
  intro j u
  simp [fill,u]

variable {n : Nat} {s t : Cell}

theorem alike.line (h : alike n s t) (i j : Axis) (e : s i = s j) : t i = t j := by
  have l := h.less (Nat.zero_le _)
  have d : enters Valuation.l := single (early.left List.mem_cons_self)
  obtain ⟨z,p,q⟩ := (l _ (panelLamp d d i j)).mp ⟨{blank with l:=s i},rfl,e.symm⟩
  exact p.trans q.symm

theorem alike.copy (h : alike (n+9) s t) (x : Spin) :
    ∃ y, alike n (batch s x) y ∧ y north = t north ∧
      project inner y = fun _ => read (y east) := by
  obtain ⟨p,r,a⟩ := h.matchMove (n:=n+6) (fillAligned east (write x) _)
  obtain ⟨q,b,c⟩ := a.matchMove (n:=n+3) (fillAligned south (write x) _)
  obtain ⟨y,d,e⟩ := c.matchMove (n:=n) (fillAligned west (write x) _)
  refine ⟨y,e,?_,?_⟩
  · exact (d north (by decide)).trans ((b north (by decide)).trans (r north (by decide)))
  have u := e.line south east (by simp [fill])
  have v := e.line west east (by simp [fill])
  funext j
  cases j <;> simp [project,inner,u,v]

end
end Tickets
