import TicketsMask

namespace Tickets
open Classical
noncomputable section

def alike (n : Nat) (s t : Cell) := ∀ f, lit f n → (f s ↔ f t)

variable {s t x : Cell} {n m : Nat}

theorem alike.less (h : alike n s t) (w : m ≤ n) : alike m s t :=
  fun f a => h f (a.raise w)

theorem alike.back (h : alike n s t) : alike n t s := fun f a => (h f a).symm

theorem isolate (n : Nat) (s : Cell) : lit (alike n s) (n+2) := by
  let U := {f : Lamp // lit f n}
  let diff : U → Lamp := fun f t => ¬ (f.val s ↔ f.val t)
  have ready : ∀ f, lit (diff f) (n+1) := by
    intro f
    by_cases h : f.val s
    · exact f.property.neg.congr fun _ => by simp [diff,h]
    exact (f.property.raise (Nat.le_succ _)).congr fun _ => by simp [diff,h]
  apply (inhibit ready).congr
  intro t
  constructor
  · intro a f v
    exact Classical.byContradiction (a ⟨_,v⟩)
  exact fun a f v => v (a f.val f.property)

theorem detect {P : Lamp} (h : ∀ s t, alike n s t → P s → P t) : lit P (n+4) := by
  let C := {s // P s}
  apply (any (A:=C) (F:=fun x => alike n x.val) (fun x => isolate n x.val)).congr
  intro s
  exact ⟨fun ⟨x,u⟩ => h _ _ u x.property,fun e => ⟨⟨s,e⟩,fun _ _ => Iff.rfl⟩⟩

def aligned (i : Axis) (s x : Cell) := ∀ j, j ≠ i → x j = s j

theorem alike.matchMove (h : alike (n+3) s t) {i : Axis} (w : aligned i s x) :
    ∃ y, aligned i t y ∧ alike n x y := by
  apply Classical.byContradiction
  intro no
  have darkT : along i (alike n x) t := fun y g a => no ⟨y,g,a⟩
  have darkS := (h _ ((isolate n x).off i)).mpr darkT
  exact darkS _ w (fun _ _ => Iff.rfl)

end
end Tickets
