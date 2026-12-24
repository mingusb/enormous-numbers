import TreeTransfer
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000


abbrev Mem := Nat → Nat
def wr (f : Mem) (j n : Nat) : Mem := fun i => if i = j then n else f i
@[simp] theorem wr_read (f : Mem) (j n : Nat) : wr f j n j = n := by simp [wr]
theorem wr_other {i j : Nat} (h : i ≠ j) (f : Mem) (n : Nat) : wr f j n i = f i := by simp [wr,h]

def pre (f : Mem) (c : Nat) := (List.range c).map f
theorem pre_s (f : Mem) (c : Nat) : pre f (c+1) = pre f c ++ [f c] := by
  simp [pre,List.range_succ]
theorem pre_w (f : Mem) (c n : Nat) : pre (wr f c n) c = pre f c := by
  apply List.map_congr_left
  intro j hj
  exact wr_other (Nat.ne_of_lt (List.mem_range.mp hj)) _ _

inductive Tail (f : Mem) : Nat → Bits → Prop
 | blank {i : Nat} (h : ∀ j, i ≤ j → f j = 0) : Tail f i zeros
 | keep {i : Nat} {s : Bits} (h : Tail f (i+1) s) : Tail f i (row (f i) ◃ s)

theorem Tail.eq {f g : Mem} {i : Nat} {s : Bits} (h : Tail f i s) (a : ∀ j, i ≤ j → g j = f j) :
    Tail g i s := by
  induction h with
  | blank h => exact .blank fun j hj => (a j hj).trans (h j hj)
  | @keep i s _ ih =>
    rw [← a i (Nat.le_refl _)]
    exact .keep (ih fun j hj => a j (by omega))

theorem Tail.unpack {f : Mem} {i : Nat} {s : Bits} (h : Tail f i s) :
    ∃ x t r, s = x ∷ t ∧ true ∷ t = row (f i) ◃ r ∧ Tail f (i+1) r := by
  cases h with
  | blank h =>
    refine ⟨false,zeros,zeros,TreeTape.blank.symm,?_,.blank fun j hj => h j (by omega)⟩
    rw [h _ (Nat.le_refl _)]
    change true ∷ zeros = true ∷ false ∷ zeros
    rw [TreeTape.blank]
  | @keep _ _ h =>
    rw [unitRow]
    exact ⟨true,_,_,rfl,(unitRow _ _).symm,h⟩

structure RAM where
  a : Nat := 0
  k : Nat := 0
  n : Nat := 0
  d : Nat := 0
  l : Nat := 0
  u : Nat := 0
  i : Nat := 0
  m : Nat := 0
  fu : Nat := 0
  v : Nat := 0
  fv : Nat := 0
  w : Nat := 0
  pos : Nat := 0
  h : Nat := 0
  j : Nat := 0
  p : Nat := 0
  x : Nat := 0
  y : Nat := 0
  c : Nat := 0
  mem : Mem := fun _ => 0

def RAM.regs (z : RAM) : List Nat := [z.k+1,z.n+1,z.d+1,z.l+1,z.u+1,z.i+1,z.m+1,z.fu+1,z.v+1,z.fv+1,z.w+1,z.pos+1,z.h+1,z.j+1,z.p+1,z.x+1,z.y+1]
def RAM.cell (z : RAM) := z.mem z.c
def RAM.edit (z : RAM) (x : Nat) := {z with mem := wr z.mem z.c x}
def RAM.back (z : RAM) (r : Bits) := false ∷ (row z.cell ◃ r)
def RAM.left (z : RAM) := z.regs ++ pre z.mem z.c
def RAM.file (z : RAM) := z.a :: 0 :: z.left
def serial : List Nat → Bits → Bits
  | [], r => r
  | n::ns, r => row n ◃ serial ns r
theorem serial_eq (ns : List Nat) (s : Bits) : serial ns s = rows ns ◃ s := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [serial,ih,rows,cat]

theorem emitClosed (a : Nat) (ks : List Nat) (n : Nat) (r : Bits) :
    closedFile a ks n r = serial (a::0::ks) (row (n+1) ◃ r) := by
  rw [closedFile,serial_eq,row_s,put]
def RAM.raw (z : RAM) (r : Bits) := serial z.file (z.back r)
def RAM.line (z : RAM) (r : Bits) := serial z.left (z.back r)
theorem RAM.rawEq (z : RAM) (r : Bits) : z.raw r = rows z.file ◃ z.back r := serial_eq _ _
theorem RAM.rawWork (z : RAM) (r : Bits) : z.raw r = work z.a 0 z.left z.cell r := z.rawEq _
theorem RAM.rawEdit (z : RAM) (x : Nat) (r : Bits) :
    (z.edit x).raw r = work z.a 0 z.left x r := by
  rw [RAM.rawWork]
  simp only [RAM.edit,RAM.cell,RAM.left,pre_w,wr_read]; rfl

def Exec (p : Nat) (l : List Nat) (x : RAM) (q : Nat) (m : List Nat) (y : RAM) :=
  ∀ r, Tail x.mem (x.c+1) r → ∃ s, Tail y.mem (y.c+1) s ∧ Goes (pos p l (x.raw r)) (pos q m (y.raw s))
def Run (p : Nat) (x : RAM) (q : Nat) (y : RAM) := ∀ l, Exec p l x q l y
def Proc (p : Nat) (x : RAM) (b : Bool) (y : RAM) :=
  ∀ q l, q+b.toNat < 333 → Exec p (q::l) x (q+b.toNat) l y

variable {p q j : Nat} {l m s : List Nat} {x y z : RAM} {b : Bool}

theorem Exec.trans (u : Exec p l x q m y) (v : Exec q m y j s z) : Exec p l x j s z := by
  intro r h
  obtain ⟨r',h',g⟩ := u r h
  obtain ⟨r'',h'',g'⟩ := v r' h'
  exact ⟨r'',h'',g.trans g'⟩
theorem Run.trans (u : Run p x q y) (v : Run q y j z) : Run p x j z :=
  fun l => (u l).trans (v l)
theorem Run.proc (u : Run p x q y) (v : Proc q y b z) : Proc p x b z :=
  fun j l h => (u (j::l)).trans (v j l h)
theorem Run.same (h : ∀ l r, Goes (pos p l (x.raw r)) (pos q l (y.raw r)))
    (e : x.mem = y.mem := by rfl) (c : x.c = y.c := by rfl) : Run p x q y := by
  intro l r hr
  exact ⟨r,by rw [←e,←c]; exact hr,h l r⟩
theorem execCall (e : opAt p = .call q) (ok : q < 333) (x : RAM) (l : List Nat) :
    Exec p l x q ((p+1)::l) x := by
  intro r h
  exact ⟨r,h,call e ok _ _⟩
theorem runJump (e : opAt p = .jump q) (ok : q < 333) (x : RAM) : Run p x q x :=
  Run.same fun l r => jump e ok l _
theorem procRet (e : opAt p = .ret b) (x : RAM) : Proc p x b x := by
  intro q l ok r h
  exact ⟨r,h,ret e ok l _⟩
theorem Proc.use (v : Proc q x b y) (e : opAt p = .call q) (ok : q < 333)
    (t : p+1+b.toNat < 333) : Run p x (p+1+b.toNat) y :=
  fun l => (execCall e ok x l).trans (v (p+1) l t)
theorem Proc.normal (v : Proc q x false y) (e : opAt p = .call q) (ok : q < 333)
    (t : p+1 < 333) : Run p x (p+1) y := v.use e ok t
theorem Proc.skip (v : Proc q x true y) (e : opAt p = .call q) (ok : q < 333)
    (t : p+2 < 333) : Run p x (p+2) y := v.use e ok t

theorem Run.edit (n : Nat) (h : ∀ l r,
    Goes (pos p l (x.raw r)) (pos q l ((x.edit n).raw r))) : Run p x q (x.edit n) := by
  intro l r hr
  exact ⟨r,hr.eq fun j hj => wr_other (by omega) _ _,h l r⟩

#print axioms Run.trans
#print axioms Proc.use

end TreeTape
