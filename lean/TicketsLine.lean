import TicketsFeed
import TicketsMatch

namespace Tickets
open Classical
noncomputable section

open Bindery (Spin Site Setting Energy)

def layout (p : Site → Axis) := ∀ i j, p i = p j → i = j
def project (p : Site → Axis) (s : Cell) : Setting := fun j => read (s (p j))
def fill (s : Cell) (i : Axis) (x : Address) : Cell := fun j => if j = i then x else s j

def measured (e : Energy) (n : Nat) :=
  ∀ p, layout p → ∀ s t, alike n s t → e (project p s) = e (project p t)

variable {n m : Nat} {s t : Cell} {p : Site → Axis} {i : Site} {e g : Energy}

theorem changeFrame (v : layout p) (x : Spin) :
    project p (fill s (p i) (write x)) = Bindery.drift i (project p s) x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [project,fill,Bindery.drift]
  have k : p j ≠ p i := fun t => h (v _ _ t)
  simp [project,fill,Bindery.drift,k,h]

theorem aligned.projected {x : Cell} (v : layout p) (u : aligned (p i) t x) :
    project p x = Bindery.drift i (project p t) (read (x (p i))) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [project,Bindery.drift]
  have k := u (p j) (fun e => h (v _ _ e))
  simp [project,k,Bindery.drift,h]

theorem measured.increase (b : measured e n) (w : n ≤ m) : measured e m :=
  fun p v s t h => b p v s t (h.less w)

theorem measured.lower (b : measured e n) (i : Site) (v : layout p) (h : alike (n+3) s t) :
    Bindery.relax i e (project p t) ≤ Bindery.relax i e (project p s) := by
  let cost := fun z y => e (Bindery.drift i (project p z) y)
  obtain ⟨x,a⟩ := (Bindery.attains (cost s) (Bindery.file 0)).1
  have step : aligned (p i) s (fill s (p i) (write x)) := by
    intro j d
    simp [fill,d]
  obtain ⟨y,r,u⟩ := h.matchMove step
  have m := b _ v _ _ u
  rw [changeFrame v,aligned.projected v r] at m
  change Bindery.low (cost t) ≤ Bindery.low (cost s)
  rw [← a]
  exact Nat.le_trans ((Bindery.attains (cost t) (Bindery.file 0)).2 _) (Nat.le_of_eq m.symm)

theorem measured.minimize (b : measured e n) (i : Site) : measured (Bindery.relax i e) (n+3) :=
  fun _ v _ _ h => Nat.le_antisymm (b.lower i v h.back) (b.lower i v h)

end
end Tickets
