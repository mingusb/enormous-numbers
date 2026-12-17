import FlatMatch

namespace Harmonics
open Classical Jack
noncomputable section
universe u v w z
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} {H : Sorts.{z}}
    [Pass I] [Pass F] [Pass G] [Pass H] {n m k : Nat}
    {x : ∀ Y, I Y → F Y} {y : ∀ Y, I Y → G Y} {f : ∀ Y, F Y → G Y}
variable {e : Desk I} {p q : ∀ Y, I Y → Prop}

set_option maxHeartbeats 1100000
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_length (e : Desk I) (t : Form F 16) :
    Gate (F:=wires (buses F) Clock) e (fun Y _ => @List.length (F Y)) 200 := by
  have l := t.list
  have f := l.map Form.num
  let b := e.with f
  let c := b.with t
  have op := f.here e
  have a := (op.ap (Gate.nil t b)).test (Gate.zero b)
  have u := (op.under t).under l
  have x := (t.here b).under l
  have xs := l.here c
  have z := t.every (l.every ((u.ap (x.cons xs)).test (u.ap xs).succ))
  apply Gate.grow
  · refine f.solve (a.and z) ?_
    intro Y i g
    dsimp only
    constructor
    · rintro ⟨s,r⟩
      funext x
      induction x with
      | nil => exact s.symm
      | cons y l h => rw [r,← h,List.length_cons]
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  decide

theorem Gate.l_member (e : Desk I) (t : Form F 16) :
    Gate (F:=wires (buses F) (wires F Flag)) e
      (fun _ _ l i => i ∈ l) 370 := by
  have s := t.list
  let b := e.with s
  let c := b.with t
  let d := c.with s
  let g := d.with s
  have j := (t.here b).under s
  have l := (((s.here e).under t).under s).under s
  have left := (s.here c).under s
  have v := ((Gate.l_append g t).ap left).ap ((j.under s).cons (s.here d))
  have h := s.some (s.some (l.test v))
  apply Gate.grow
  · refine (s.abstract (t.map Form.truth) (t.abstract Form.truth h)).congr ?_
    exact fun _ _ => funext fun _ => funext fun _ => propext List.mem_iff_append.symm
  decide

theorem Gate.toggle {x : ∀ Y, I Y → Bool} (s : Gate (F:=fixedAt Bool) e x n) :
    Gate (F:=fixedAt Bool) e (fun Y i => !(x Y i)) (n+10) := by
  have z := Form.bit.here e
  apply Gate.grow
  · refine Form.bit.solve (((s.under Form.bit).test z).neg) ?_
    intro Y i j
    dsimp only
    cases x Y i <;> cases j <;> simp
  omega

end
end Harmonics
