import GalleryMatch

/-! The first twenty tiles carry the old configuration. The extra
five stay fixed throughout any one simulated move. -/

namespace Galleries
open Classical
noncomputable section

open Exchanges (Slot Direction Office move)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses

def enlarge (i : Slot) : Space := ⟨i.val, by omega⟩

def office (x : Image) : Office :=
  ⟨fun i => mail (x.1 (enlarge i)), recover x.2⟩

def fixed (d : Direction) (k : Space) := ∀ i, some i = d → enlarge i ≠ k

def line (d : Direction) : Plot Image := fun x y =>
  (∀ k, fixed d k → x.1 k = y.1 k) ∧ (none ≠ d → x.2 = y.2)

theorem line0 (d) : printAt 0 (line d) := by
  cases d with
  | none => exact ((across (fixed none)).take (art.all _ _)).sameAs (by simp [line,meet])
  | some k => exact ((across (fixed (some k))).take colours).sameAs (by simp [line,meet,same])

variable {x y z : Image} {d : Direction}

theorem turnLine (a : line d x y) : line d y x :=
  ⟨fun k h => (a.1 k h).symm,fun h => (a.2 h).symm⟩

theorem walk (a : line d x y) (b : line d y z) : line d x z :=
  ⟨fun k h => (a.1 k h).trans (b.1 _ h),fun h => (a.2 h).trans (b.2 h)⟩

theorem acts (a : line d x y) : move d (office x) (office y) := by
  constructor
  · intro i h
    apply congrArg mail
    apply a.1
    intro j w e
    have t : j = i := Fin.ext (congrArg (fun k : Space => k.val) e)
    exact h (t ▸ w)
  exact fun h => congrArg recover (a.2 h)

def replace (x : Image) (p : Office) : Image :=
  (fun k => if h : k.val < 20 then draw (p.slot ⟨k.val,h⟩) else x.1 k,paint p.tray)

theorem replaced (x p) : office (replace x p) = p := by
  have a (i : Slot) : (replace x p).1 (enlarge i) = draw (p.slot i) := by
    simp [replace,enlarge]
  unfold office
  simp only [a,mailDraw]
  rw [show (replace x p).2 = paint p.tray from rfl,recovered]

theorem realizes {p} (u : move d (office x) p) : line d x (replace x p) := by
  constructor
  · intro k b
    by_cases h : k.val < 20
    · let i : Slot := ⟨k.val,h⟩
      have q := u.1 i (fun a => b i a rfl)
      change mail (x.1 k) = p.slot i at q
      change x.1 k = if e : k.val < 20 then draw (p.slot ⟨k.val,e⟩) else x.1 k
      rw [dite_eq_left h,← q,drawMail]
    simp [replace,h]
  intro b
  change x.2 = paint p.tray
  rw [← u.2 b]
  exact (repainted _).symm

theorem separate (a : line d x y) (u : office x = office y) : x = y := by
  apply Prod.ext
  · funext k
    by_cases b : k.val < 20
    · exact mailEq.mp (congrArg (fun p : Office => p.slot ⟨k.val,b⟩) u)
    apply a.1
    intro i _ h
    have := congrArg (fun k : Space => k.val) h
    unfold enlarge at this
    simp only at this
    omega
  simpa only [office,repainted] using congrArg (fun p : Office => paint p.tray) u

end
end Galleries
