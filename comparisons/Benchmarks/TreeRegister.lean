import TreeState
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops

theorem zero_k (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 2)) (ok : p+1 < 333) (h : z.k = 0) :
    Run p z (p+1) z := by
  refine Run.same ?_
  intro l r
  have t := closed_zero [] op ok l z.a (serial ([z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [← h] at t
  simp only [emitClosed] at t
  exact t

theorem dec_k (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 2)) (ok : p+2 < 333) (h : z.k > 0) :
    Run p z (p+2) {z with k:=z.k-1} := by
  refine Run.same ?_
  intro l r
  have t := closed_sub [] op ok l z.a (z.k-1) (serial ([z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [Nat.sub_add_cancel h] at t
  simp only [emitClosed] at t
  exact t

theorem put_k (z : RAM) : Proc 313 z false {z with a:=0, k:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=313) [] rfl (by decide) rfl (q:=q) ok l z.a z.k (serial ([z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem inc_n (z : RAM) {p : Nat} (op : opAt p = .data (.reg true 3)) (ok : p+1 < 333) :
    Run p z (p+1) {z with n:=z.n+1} := by
  refine Run.same ?_
  intro l r
  have t := closed_add [z.k+1] op ok l z.a z.n (serial ([z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_n (z : RAM) : Proc 285 z false {z with a:=z.a+z.n} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=285) [z.k+1] rfl (by decide) rfl (q:=q) ok l z.a z.n (serial ([z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem short_d (z : RAM) : Run 4 z 6 {z with a:=0, d:=z.a} := by
  refine Run.same ?_
  intro l r
  have t := writeShort (p:=4) [z.k+1,z.n+1] rfl (by decide) rfl l z.a z.d (serial ([z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_d (z : RAM) : Proc 269 z false {z with a:=z.a+z.d} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=269) [z.k+1,z.n+1] rfl (by decide) rfl (q:=q) ok l z.a z.d (serial ([z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem short_l (z : RAM) : Run 7 z 9 {z with a:=0, l:=z.a} := by
  refine Run.same ?_
  intro l r
  have t := writeShort (p:=7) [z.k+1,z.n+1,z.d+1] rfl (by decide) rfl l z.a z.l (serial ([z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem inc_l (z : RAM) {p : Nat} (op : opAt p = .data (.reg true 5)) (ok : p+1 < 333) :
    Run p z (p+1) {z with l:=z.l+1} := by
  refine Run.same ?_
  intro l r
  have t := closed_add [z.k+1,z.n+1,z.d+1] op ok l z.a z.l (serial ([z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_l (z : RAM) : Proc 281 z false {z with a:=z.a+z.l} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=281) [z.k+1,z.n+1,z.d+1] rfl (by decide) rfl (q:=q) ok l z.a z.l (serial ([z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem zero_u (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 6)) (ok : p+1 < 333) (h : z.u = 0) :
    Run p z (p+1) z := by
  refine Run.same ?_
  intro l r
  have t := closed_zero [z.k+1,z.n+1,z.d+1,z.l+1] op ok l z.a (serial ([z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [← h] at t
  simp only [emitClosed] at t
  exact t

theorem dec_u (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 6)) (ok : p+2 < 333) (h : z.u > 0) :
    Run p z (p+2) {z with u:=z.u-1} := by
  refine Run.same ?_
  intro l r
  have t := closed_sub [z.k+1,z.n+1,z.d+1,z.l+1] op ok l z.a (z.u-1) (serial ([z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [Nat.sub_add_cancel h] at t
  simp only [emitClosed] at t
  exact t

theorem inc_u (z : RAM) {p : Nat} (op : opAt p = .data (.reg true 6)) (ok : p+1 < 333) :
    Run p z (p+1) {z with u:=z.u+1} := by
  refine Run.same ?_
  intro l r
  have t := closed_add [z.k+1,z.n+1,z.d+1,z.l+1] op ok l z.a z.u (serial ([z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_u (z : RAM) : Proc 289 z false {z with a:=z.a+z.u} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=289) [z.k+1,z.n+1,z.d+1,z.l+1] rfl (by decide) rfl (q:=q) ok l z.a z.u (serial ([z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_u (z : RAM) : Proc 317 z false {z with a:=0, u:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=317) [z.k+1,z.n+1,z.d+1,z.l+1] rfl (by decide) rfl (q:=q) ok l z.a z.u (serial ([z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem inc_i (z : RAM) {p : Nat} (op : opAt p = .data (.reg true 7)) (ok : p+1 < 333) :
    Run p z (p+1) {z with i:=z.i+1} := by
  refine Run.same ?_
  intro l r
  have t := closed_add [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1] op ok l z.a z.i (serial ([z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_i (z : RAM) : Proc 277 z false {z with a:=z.a+z.i} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=277) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1] rfl (by decide) rfl (q:=q) ok l z.a z.i (serial ([z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_i (z : RAM) : Proc 309 z false {z with a:=0, i:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=309) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1] rfl (by decide) rfl (q:=q) ok l z.a z.i (serial ([z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem short_m (z : RAM) : Run 49 z 51 {z with a:=0, m:=z.a} := by
  refine Run.same ?_
  intro l r
  have t := writeShort (p:=49) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1] rfl (by decide) rfl l z.a z.m (serial ([z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem inc_m (z : RAM) {p : Nat} (op : opAt p = .data (.reg true 8)) (ok : p+1 < 333) :
    Run p z (p+1) {z with m:=z.m+1} := by
  refine Run.same ?_
  intro l r
  have t := closed_add [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1] op ok l z.a z.m (serial ([z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_m (z : RAM) : Proc 283 z false {z with a:=z.a+z.m} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=283) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1] rfl (by decide) rfl (q:=q) ok l z.a z.m (serial ([z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem short_fu (z : RAM) : Run 78 z 80 {z with a:=0, fu:=z.a} := by
  refine Run.same ?_
  intro l r
  have t := writeShort (p:=78) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1] rfl (by decide) rfl l z.a z.fu (serial ([z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_fu (z : RAM) : Proc 271 z false {z with a:=z.a+z.fu} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=271) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1] rfl (by decide) rfl (q:=q) ok l z.a z.fu (serial ([z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem zero_v (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 10)) (ok : p+1 < 333) (h : z.v = 0) :
    Run p z (p+1) z := by
  refine Run.same ?_
  intro l r
  have t := closed_zero [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1] op ok l z.a (serial ([z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [← h] at t
  simp only [emitClosed] at t
  exact t

theorem dec_v (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 10)) (ok : p+2 < 333) (h : z.v > 0) :
    Run p z (p+2) {z with v:=z.v-1} := by
  refine Run.same ?_
  intro l r
  have t := closed_sub [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1] op ok l z.a (z.v-1) (serial ([z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [Nat.sub_add_cancel h] at t
  simp only [emitClosed] at t
  exact t

theorem add_v (z : RAM) : Proc 291 z false {z with a:=z.a+z.v} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=291) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1] rfl (by decide) rfl (q:=q) ok l z.a z.v (serial ([z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_v (z : RAM) : Proc 319 z false {z with a:=0, v:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=319) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1] rfl (by decide) rfl (q:=q) ok l z.a z.v (serial ([z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem short_fv (z : RAM) : Run 99 z 101 {z with a:=0, fv:=z.a} := by
  refine Run.same ?_
  intro l r
  have t := writeShort (p:=99) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1] rfl (by decide) rfl l z.a z.fv (serial ([z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_fv (z : RAM) : Proc 273 z false {z with a:=z.a+z.fv} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=273) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1] rfl (by decide) rfl (q:=q) ok l z.a z.fv (serial ([z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem zero_w (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 12)) (ok : p+1 < 333) (h : z.w = 0) :
    Run p z (p+1) z := by
  refine Run.same ?_
  intro l r
  have t := closed_zero [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1] op ok l z.a (serial ([z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [← h] at t
  simp only [emitClosed] at t
  exact t

theorem dec_w (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 12)) (ok : p+2 < 333) (h : z.w > 0) :
    Run p z (p+2) {z with w:=z.w-1} := by
  refine Run.same ?_
  intro l r
  have t := closed_sub [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1] op ok l z.a (z.w-1) (serial ([z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [Nat.sub_add_cancel h] at t
  simp only [emitClosed] at t
  exact t

theorem add_w (z : RAM) : Proc 293 z false {z with a:=z.a+z.w} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=293) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1] rfl (by decide) rfl (q:=q) ok l z.a z.w (serial ([z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_w (z : RAM) : Proc 321 z false {z with a:=0, w:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=321) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1] rfl (by decide) rfl (q:=q) ok l z.a z.w (serial ([z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem inc_pos (z : RAM) {p : Nat} (op : opAt p = .data (.reg true 13)) (ok : p+1 < 333) :
    Run p z (p+1) {z with pos:=z.pos+1} := by
  refine Run.same ?_
  intro l r
  have t := closed_add [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1] op ok l z.a z.pos (serial ([z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem zero_pos (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 13)) (ok : p+1 < 333) (h : z.pos = 0) :
    Run p z (p+1) z := by
  refine Run.same ?_
  intro l r
  have t := closed_zero [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1] op ok l z.a (serial ([z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [← h] at t
  simp only [emitClosed] at t
  exact t

theorem dec_pos (z : RAM) {p : Nat} (op : opAt p = .data (.reg false 13)) (ok : p+2 < 333) (h : z.pos > 0) :
    Run p z (p+2) {z with pos:=z.pos-1} := by
  refine Run.same ?_
  intro l r
  have t := closed_sub [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1] op ok l z.a (z.pos-1) (serial ([z.h+1,z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  rw [Nat.sub_add_cancel h] at t
  simp only [emitClosed] at t
  exact t

theorem add_h (z : RAM) : Proc 275 z false {z with a:=z.a+z.h} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=275) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1] rfl (by decide) rfl (q:=q) ok l z.a z.h (serial ([z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_h (z : RAM) : Proc 307 z false {z with a:=0, h:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=307) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1] rfl (by decide) rfl (q:=q) ok l z.a z.h (serial ([z.j+1,z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_j (z : RAM) : Proc 279 z false {z with a:=z.a+z.j} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=279) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1] rfl (by decide) rfl (q:=q) ok l z.a z.j (serial ([z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_j (z : RAM) : Proc 311 z false {z with a:=0, j:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=311) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1] rfl (by decide) rfl (q:=q) ok l z.a z.j (serial ([z.p+1,z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_p (z : RAM) : Proc 287 z false {z with a:=z.a+z.p} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=287) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1] rfl (by decide) rfl (q:=q) ok l z.a z.p (serial ([z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_p (z : RAM) : Proc 315 z false {z with a:=0, p:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=315) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1] rfl (by decide) rfl (q:=q) ok l z.a z.p (serial ([z.x+1,z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_x (z : RAM) : Proc 295 z false {z with a:=z.a+z.x} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=295) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1] rfl (by decide) rfl (q:=q) ok l z.a z.x (serial ([z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_x (z : RAM) : Proc 323 z false {z with a:=0, x:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=323) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1] rfl (by decide) rfl (q:=q) ok l z.a z.x (serial ([z.y+1] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem add_y (z : RAM) : Proc 297 z false {z with a:=z.a+z.y} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := loadReg (p:=297) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1] rfl (by decide) rfl (q:=q) ok l z.a z.y (serial ([] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

theorem put_y (z : RAM) : Proc 325 z false {z with a:=0, y:=z.a} := by
  intro q l ok r tail
  refine ⟨r,tail,?_⟩
  have t := writeReg (p:=325) [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1] rfl (by decide) rfl (q:=q) ok l z.a z.y (serial ([] ++ pre z.mem z.c) (z.back r))
  simp only [emitClosed] at t
  exact t

#print axioms add_y
#print axioms put_x
end Ops

end TreeTape
