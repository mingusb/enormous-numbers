import CaucusModel

namespace Caucus
open Classical
noncomputable section

open Tickets (Axis Cell)
open Tickets.Axis

def group : Axis → Role
  | north => some (false,false)
  | east => some (false,true)
  | south => some (true,false)
  | west => some (true,true)

def window : Axis → Role
  | north => none
  | east => group north
  | south => group east
  | west => group south

theorem groupLayout : Layout group := by
  intro i j
  cases i <;> cases j <;> simp [group]

theorem windowLayout : Layout window := by
  intro i j
  cases i <;> cases j <;> simp [window,group]

def free := Tickets.axes.map group
def equal (t : Profile) := ∃ j, ∀ a, t (group a) = mark j

def blank (n : Nat) : Form :=
  {complete Tickets.blank with balance := fun _ => n}

theorem sameNumber : ballot 0 equal := by
  let f : Field := fun z => mark (z.balance false)
  have reg : f ∈ fields := by
    have g : transcribe (fun v => Tickets.numeral v.m) ∈ fields := by
      apply inventory
      unfold Tickets.cards Tickets.initial
      repeat' first | apply List.mem_append_left
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have e : transcribe (fun v => Tickets.numeral v.m) = f := funext fun _ => encodeNumber _
    exact e ▸ g
  rw [ballot]
  refine ⟨Tickets.axes.map fun i => (group i,f),?_,?_⟩
  · intro x b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
    exact List.mem_flatMap.mpr ⟨group i,allRoles _,List.mem_map.mpr ⟨_,nativeField reg,rfl⟩⟩
  funext t
  apply propext
  constructor
  · rintro ⟨j,h⟩
    refine ⟨blank j,?_⟩
    intro x u
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    exact h i
  rintro ⟨z,p⟩
  exact ⟨_,fun i => p _ (List.mem_map.mpr ⟨i,Tickets.axis i,rfl⟩)⟩

theorem fixed {s t} (h : district free s t) : s none = t none :=
  h none (by simp [free,Tickets.axes,group])

def meeting (i j : Nat) : Profile := fun k => if k = none then mark i else mark j

theorem visit (i j) : district free (delegate i) (meeting i j) ∧
    ∀ a, meeting i j (group a) = mark j := by
  constructor
  · intro k h
    rcases k with _ | ⟨(_|_),(_|_)⟩ <;> simp_all [free,Tickets.axes,group,delegate,meeting]
  intro a
  cases a <;> rfl

theorem sameCell {t : Profile} {j : Nat} (w : ∀ a, t (group a) = mark j) :
    shrink group t = Tickets.start j := by
  funext i
  rw [shrink,w,readNumber]
  rfl

end
end Caucus
