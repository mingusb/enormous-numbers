import BoardTransfer

/-!
Two-symbol transition tables. All machine executions below are the
published Dovetail.run, including the initially blank tape and the
one step charged for a transition into the halt state.
-/
namespace BoardTransfer.Frame
open TreeColors Dovetail Classical
noncomputable section

variable {C D E : Frame} {m n i j : Nat}

abbrev Field := Nat → Nat → Bool
abbrev Line := Nat → Bool

def Fields (C : Frame) (f g : Field) :=
  C.Pairing (fun a b => f a b = true) (fun a b => g a b = true)
def Lines (C : Frame) (f g : Line) := C.Fields (fun a _ => f a) (fun a _ => g a)

theorem Fields.up {f g} (l : C.Fields f g) (s : C.Sub D) : D.Fields f g := Pairing.up l s
theorem Fields.rev {f g} (l : C.Fields f g) : C.flip.Fields g f := Pairing.rev l
theorem Lines.up {f g} (l : C.Lines f g) (s : C.Sub D) : D.Lines f g := Fields.up l s
theorem Lines.rev {f g} (l : C.Lines f g) : C.flip.Lines g f := Fields.rev l

theorem drawField (C : Frame) (h : 1 ≤ C.d) (f : Field) :
    ∃ D g, C.Sub D ∧ D.d + 1 = C.d ∧ D.Fields f g := by
  obtain ⟨D,Q,s,d,w⟩ := C.draw h (fun a b => f a b = true)
  refine ⟨D,fun a b => decide (Q a b),s,d,?_⟩
  intro E p e a b i j l r
  exact (w p e l r).trans (decide_eq_true_iff.symm)

theorem drawLine (C : Frame) (h : 1 ≤ C.d) (f : Line) :
    ∃ D g, C.Sub D ∧ D.d + 1 = C.d ∧ D.Lines f g := by
  obtain ⟨D,g,s,d,w⟩ := C.drawField h (fun a _ => f a)
  refine ⟨D,fun a => g a a,s,d,?_⟩
  intro E p e a b i j l _
  exact w p e l l

theorem Fields.same {f g} (l : C.Fields f g) (d : 4 ≤ C.d) (a : C.Num m n) (b : C.Num i j) :
    f m i = g n j := by
  have v : f m i = true ↔ g n j = true := l C.refl d a b
  exact Bool.eq_iff_iff.mpr v

theorem Lines.same {f g} (l : C.Lines f g) (d : 4 ≤ C.d) (a : C.Num m n) :
    f m = g n := Fields.same l d a a

/-- A column of the transition table, for a fixed symbol under the head.
A destination outside the working states encodes the halt instruction. -/
structure Column where
  target : Nat → Nat
  write : Line
  right : Line

structure Program where
  off : Column
  onBit : Column

def Column.act (a : Column) (n i : Nat) : Action :=
  if a.target i < n then .go (a.write i) (a.right i) (a.target i) else .halt

def Program.row (p : Program) (n i : Nat) : Action × Action :=
  (p.off.act n i,p.onBit.act n i)

def Program.table (p : Program) (n : Nat) : Machine :=
  List.ofFn (fun i : Fin n => p.row n i.val)

def Program.act (p : Program) (n i : Nat) (read : Bool) : Action :=
  if i < n then (if read then p.onBit.act n i else p.off.act n i) else .halt

theorem Column.legal (a : Column) (n i) : (a.act n i).legal n := by
  unfold act
  split
  · exact ‹a.target i < n›
  · exact True.intro

theorem Program.legal (p : Program) (n) : p.table n ∈ tables n := by
  rw [memTables]
  constructor
  · simp [table]
  intro r h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact ⟨Column.legal _ _ _,Column.legal _ _ _⟩

theorem Program.lookup (p : Program) (n) (h : Head) :
    instruction (p.table n) h = p.act n h.state (h.right.headD false) := by
  unfold instruction act
  by_cases l : h.state < n
  · have k : h.state < (p.table n).length := by simpa [table] using l
    rw [List.getElem?_eq_getElem k, ite_eq_left l]
    simp [table,row]
  · have k : (p.table n).length ≤ h.state := by simpa [table] using Nat.le_of_not_gt l
    rw [List.getElem?_eq_none k, ite_eq_right l]

def fromActions (n : Nat) (f : Nat → Action) : Column :=
  ⟨fun i => match f i with | .go _ _ t => t | .halt => n,
   fun i => match f i with | .go w _ _ => w | .halt => false,
   fun i => match f i with | .go _ d _ => d | .halt => false⟩

theorem restored {f : Nat → Action} (ok : (f i).legal n) :
    (fromActions n f).act n i = f i := by
  cases h : f i with
  | halt => simp [Column.act,fromActions,h]
  | go w d t =>
    rw [h] at ok
    simp [Column.act,fromActions,h,show t < n from ok]

theorem represents {m : Machine} (h : m ∈ tables n) : ∃ p : Program, p.table n = m := by
  obtain ⟨hl,ok⟩ := memTables.mp h
  let rowAt := fun i : Nat => m[i]?.getD (.halt,.halt)
  let f := fun i => (rowAt i).1
  let g := fun i => (rowAt i).2
  refine ⟨⟨fromActions n f,fromActions n g⟩,?_⟩
  apply List.ext_getElem (by simp [Program.table,hl])
  intro i _ hi
  have r : rowAt i = m[i] := by simp [rowAt,List.getElem?_eq_getElem hi]
  have k := ok (rowAt i) (r.symm ▸ List.getElem_mem hi)
  simp only [Program.table,List.getElem_ofFn,Program.row]
  rw [restored (f:=f) (i:=i) k.1,restored (f:=g) (i:=i) k.2]
  exact r


structure Columns (C : Frame) (a b : Column) : Prop where
  target : C.Fn a.target b.target
  write : C.Lines a.write b.write
  right : C.Lines a.right b.right

structure Programs (C : Frame) (p q : Program) : Prop where
  off : C.Columns p.off q.off
  onBit : C.Columns p.onBit q.onBit

variable {a b : Column} {p q : Program}

theorem Columns.up (l : C.Columns a b) (s : C.Sub D) : D.Columns a b :=
  ⟨l.target.up s,l.write.up s,l.right.up s⟩
theorem Programs.up (l : C.Programs p q) (s : C.Sub D) : D.Programs p q :=
  ⟨l.off.up s,l.onBit.up s⟩

theorem drawColumn (C : Frame) (d : 8 ≤ C.d) (a : Column) :
    ∃ D b, C.Sub D ∧ D.d + 3 = C.d ∧ D.Columns a b := by
  obtain ⟨D,t,s,e,x⟩ := C.mapFn d a.target
  obtain ⟨E,w,u,r,y⟩ := D.drawLine (by omega) a.write
  obtain ⟨F,v,g,h,z⟩ := E.drawLine (by omega) a.right
  exact ⟨F,⟨t,w,v⟩,(s.thenSub u).thenSub g,by omega,
    ⟨(x.up u).up g,y.up g,z⟩⟩

theorem drawProgram (C : Frame) (d : 11 ≤ C.d) (p : Program) :
    ∃ D q, C.Sub D ∧ D.d + 6 = C.d ∧ D.Programs p q := by
  obtain ⟨D,a,s,e,x⟩ := C.drawColumn (by omega) p.off
  obtain ⟨E,b,u,r,y⟩ := D.drawColumn (by omega) p.onBit
  exact ⟨E,⟨a,b⟩,s.thenSub u,by omega,⟨x.up u,y⟩⟩

inductive Actions (C : Frame) : Action → Action → Prop where
  | halt : Actions C .halt .halt
  | go (w d : Bool) {i j} : C.Num i j → Actions C (.go w d i) (.go w d j)

theorem Columns.act (l : C.Columns a b) (d : 5 ≤ C.d)
    (size : C.Num m n) (state : C.Num i j) :
    ∃ D, C.Sub D ∧ D.d + 1 = C.d ∧ D.Actions (a.act m i) (b.act n j) := by
  obtain ⟨D,s,e,x⟩ := l.target.value state d
  refine ⟨D,s,e,?_⟩
  unfold Column.act
  rw [l.write.same (by omega) state,l.right.same (by omega) state]
  by_cases h : a.target i < m
  · rw [ite_eq_left h,ite_eq_left ((x.lt (s.num size)).mp h)]
    exact .go _ _ x
  · rw [ite_eq_right h,ite_eq_right (mt (x.lt (s.num size)).mpr h)]
    exact .halt

theorem Programs.act (l : C.Programs p q) (d : 5 ≤ C.d)
    (size : C.Num m n) (state : C.Num i j) (read : Bool) :
    ∃ D, C.Sub D ∧ D.d + 1 = C.d ∧
      D.Actions (p.act m i read) (q.act n j read) := by
  unfold Program.act
  by_cases h : i < m
  · rw [ite_eq_left h,ite_eq_left ((state.lt size).mp h)]
    cases read with
    | false => exact l.off.act d size state
    | true => exact l.onBit.act d size state
  · rw [ite_eq_right h,ite_eq_right (mt (state.lt size).mpr h)]
    obtain ⟨D,s,e,_⟩ := C.playZero (by omega)
    exact ⟨D,s,e,.halt⟩

end
end BoardTransfer.Frame
