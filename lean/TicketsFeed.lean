import TicketsCards
import OctaveVictory

/-! Comparison only. Prefix words have a unique left-to-right parse,
including in front of an arbitrary suffix. -/
namespace Tickets
open Classical
noncomputable section

open Locks

def printTree : Object → Address
  | .literal i v => ink i v
  | .pair x y => paste (printTree x) (printTree y)

theorem cancel {x y : Object} {u v : List Letter}
    (p : (printTree x).val ++ u = (printTree y).val ++ v) : x = y ∧ u = v := by
  induction x generalizing u v y with
  | literal i x =>
    cases y with
    | literal => simpa [printTree,ink] using p
    | pair => simp [printTree,ink,paste] at p
  | pair a b left right =>
    cases y with
    | literal => simp [printTree,ink,paste] at p
    | pair c d =>
      simp only [printTree,paste,List.cons_append,List.cons.injEq,List.append_assoc] at p
      obtain ⟨r,q⟩ := left p.2
      obtain ⟨s,t⟩ := right q
      rw [r,s,t]
      exact ⟨rfl,rfl⟩

theorem parses (u : Address) : ∃ x, printTree x = u := by
  obtain ⟨l,w⟩ := u
  induction w with
  | ink a => exact ⟨.literal a.1 a.2,rfl⟩
  | paste _ _ a b =>
    obtain ⟨x,p⟩ := a
    obtain ⟨y,q⟩ := b
    exact ⟨.pair x y,by rw [printTree,p,q]; rfl⟩

def parse (u : Address) := choose (parses u)
theorem code (u : Address) : printTree (parse u) = u := choose_spec (parses _)
theorem original (x : Object) : parse (printTree x) = x :=
  (cancel (u:=[]) (v:=[]) (x:=parse (printTree x)) (y:=x) (by rw [code])).1

def write (x : Bindery.Spin) := printTree (Bindery.unplant x)
def read (c : Address) := Bindery.plant (parse c)

@[simp] theorem readWrite (x) : read (write x) = x := by
  rw [read,write,original,Bindery.right]

@[simp] theorem writeRead (x) : write (read x) = x := by
  rw [read,write,Bindery.back,code]

theorem writeJoin (x y) :
    write (Bindery.join x y) = paste (write x) (write y) := by
  have h : Bindery.join x y = Bindery.plant (.pair (Bindery.unplant x) (Bindery.unplant y)) := by
    rw [Bindery.plant,Bindery.right,Bindery.right]
  rw [write,h,Bindery.back,printTree]
  rfl

theorem readNumber (i) : read (numeral i) = Bindery.file i := by
  change read (printTree (natural i)) = _
  rw [read,original]
  rfl

end
end Tickets
