import TreeRegister
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops

variable (z : RAM) {p : Nat}

theorem inc_a (op : opAt p = .data (.reg true 0)) (ok : p+1 < 333) :
    Run p z (p+1) {z with a:=z.a+1} := by
  refine Run.same ?_
  intro l r
  exact accum.add op ok l z.a (row 0 ◃ z.line r)
theorem zero_a (op : opAt p = .data (.reg false 0)) (ok : p+1 < 333) (h : z.a = 0) :
    Run p z (p+1) z := by
  refine Run.same ?_
  intro l r
  have t := accum.zero op ok l (row 0 ◃ z.line r)
  change Goes (pos p l (row z.a ◃ row 0 ◃ z.line r)) (pos _ _ (row z.a ◃ row 0 ◃ z.line r))
  rw [h]
  exact t
theorem dec_a (op : opAt p = .data (.reg false 0)) (ok : p+2 < 333) (h : z.a > 0) :
    Run p z (p+2) {z with a:=z.a-1} := by
  refine Run.same ?_
  intro l r
  have t := accum.sub op ok l (z.a-1) (row 0 ◃ z.line r)
  rw [Nat.sub_add_cancel h] at t
  exact t
theorem add_cell : Proc 259 z false {z with a:=z.a+z.cell} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  rw [RAM.rawWork,RAM.rawWork]
  exact addAt l z.left r (q:=q) ok z.a z.cell
theorem put_cell : Proc 299 z false {(z.edit z.a) with a:=0} := by
  intro q l ok r tail
  refine ⟨r,tail.eq (fun j hj => wr_other (by omega) _ _),?_⟩
  change Goes _ (pos _ _ (({z with a:=0} : RAM).edit z.a |>.raw r))
  rw [RAM.rawWork,RAM.rawEdit]
  exact putAt l z.left r (q:=q) ok z.a z.cell
theorem inc_cell (op : opAt p = .data (.here true)) (ok : p+1 < 333) :
    Run p z (p+1) (z.edit (z.cell+1)) := by
  refine Run.edit _ ?_
  intro l r
  rw [RAM.rawWork,RAM.rawEdit,workN,workN]
  exact (selected _ _).add op ok _ _ _
theorem clear_cell (d : opAt p = .data (.here false))
    (e : opAt (p+1) = .jump (p+3)) (f : opAt (p+2) = .jump p) (ok : p+3 < 333) :
    Run p z (p+3) (z.edit 0) := by
  refine Run.edit _ ?_
  intro l r
  rw [RAM.rawWork,RAM.rawEdit]
  exact clearAt _ _ _ d e f ok _ _
theorem slide (op : opAt p = .data .right) (ok : p+1 < 333) :
    Run p z (p+1) {z with c:=z.c+1} := by
  intro l r tail
  obtain ⟨x,t,s,e,u,h⟩ := tail.unpack
  refine ⟨s,h,?_⟩
  have eq : ({z with c:=z.c+1} : RAM).file = z.file ++ [z.cell] := by
    simp [RAM.file,RAM.left,pre_s,RAM.cell,List.append_assoc]; rfl
  rw [RAM.rawEq,RAM.rawEq,eq,rows_add,show rows [z.cell] = row z.cell by simp [rows],cat]
  change Goes (pos p l (rows z.file ◃ false ∷ (row z.cell ◃ r)))
    (pos _ _ (rows z.file ◃ row z.cell ◃ false ∷ (row (z.mem (z.c+1)) ◃ s)))
  rw [e,← u]
  exact moveRight op ok l z.a (0::z.left) _ x t

theorem retreat (op : opAt p = .data .left) (ok : p+1 < 333) (h : z.c > 0) :
    Run p z (p+1) {z with c:=z.c-1} := by
  intro l r tail
  let u := {z with c:=z.c-1}
  have e : u.c+1 = z.c := Nat.sub_add_cancel h
  refine ⟨row z.cell ◃ r,?_,?_⟩
  · change Tail z.mem (u.c+1) _
    rw [e]
    exact .keep tail
  have eq : z.file = u.file ++ [u.cell] := by
    have a := pre_s z.mem u.c
    rw [e] at a
    simp only [RAM.file,RAM.left,a,List.cons_append,List.append_assoc]; rfl
  rw [RAM.rawEq,RAM.rawEq,eq,rows_add,show rows [u.cell] = row u.cell by simp [rows],cat]
  exact moveLeft op ok l u.a (0::u.left) u.cell (row z.cell ◃ r)

end Ops
#print axioms Ops.slide
#print axioms Ops.retreat
#print axioms Ops.put_cell

end TreeTape
