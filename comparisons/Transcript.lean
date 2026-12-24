import BinaryRules

/-!
A tape is split at the scanned square. The two infinite Boolean functions
are indexed from the nearest neighbour outwards. The local equations
below characterize all times of Dovetail.run, even after a halt.
-/
namespace BoardTransfer.Frame
open TreeColors Dovetail Classical
noncomputable section

structure View where
  live : Bool
  state : Nat
  read : Bool
  left : Line
  right : Line

abbrev Trace := Nat → View

def bit (l : List Bool) (k : Nat) := l[k]?.getD false

theorem bit_zero (l : List Bool) : bit l 0 = l.headD false := by
  cases l <;> rfl

theorem bit_tail (l : List Bool) (k : Nat) : bit l.tail k = bit l (k+1) := by
  cases l <;> rfl

def view : Option Head → View
  | none => ⟨false,0,false,fun _ => false,fun _ => false⟩
  | some h => ⟨true,h.state,h.right.headD false,bit h.left,bit h.right.tail⟩

def history (m : Machine) : Trace := fun i => view (run ⟨m,[]⟩ i)

def current (n : Nat) (p : Program) (x : View) : Action :=
  if x.live then p.act n x.state x.read else .halt

def InitAt (x : View) (k : Nat) :=
  x.live = true ∧ x.state = 0 ∧ x.read = false ∧ x.left k = false ∧ x.right k = false

def StepAt (a : Action) (x y : View) (k : Nat) : Prop :=
  match a with
  | .halt => y.live = false ∧ y.state = 0 ∧ y.read = false ∧
      y.left k = false ∧ y.right k = false
  | .go w true t => y.live = true ∧ y.state = t ∧ y.read = x.right 0 ∧
      y.left 0 = w ∧ y.left (k+1) = x.left k ∧ y.right k = x.right (k+1)
  | .go w false t => y.live = true ∧ y.state = t ∧ y.read = x.left 0 ∧
      y.right 0 = w ∧ y.right (k+1) = x.right k ∧ y.left k = x.left (k+1)

def Correct (n : Nat) (p : Program) (T : Trace) :=
  (∀ k, InitAt (T 0) k) ∧
  ∀ t k, StepAt (current n p (T t)) (T t) (T (t+1)) k

theorem actual_step (n : Nat) (p : Program) (h : Option Head) (k) :
    StepAt (current n p (view h)) (view h) (view (step (p.table n) h)) k := by
  cases h with
  | none => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | some h =>
    simp only [current,step,Program.lookup,view,ite_true]
    cases p.act n h.state (h.right.headD false) with
    | halt => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | go w dir t =>
      cases dir with
      | true => exact ⟨rfl,rfl,(bit_zero _).symm,rfl,rfl,bit_tail _ k⟩
      | false => exact ⟨rfl,rfl,(bit_zero _).symm,rfl,rfl,bit_tail _ k⟩

theorem actual (n : Nat) (p : Program) : Correct n p (history (p.table n)) := by
  constructor
  · intro k
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro t k
    exact actual_step n p (run ⟨p.table n,[]⟩ t) k

theorem sameView {x y : View} (l : x.live = y.live) (s : x.state = y.state)
    (q : x.read = y.read) (a : ∀ k, x.left k = y.left k) (b : ∀ k, x.right k = y.right k) :
    x = y := by
  cases x
  cases y
  simp only [View.mk.injEq]
  exact ⟨l,s,q,funext a,funext b⟩

theorem sameStep {a : Action} {x y z : View} (p : ∀ k, StepAt a x y k)
    (q : ∀ k, StepAt a x z k) : y = z := by
  cases a with
  | halt =>
    simp only [StepAt] at p q
    exact sameView ((p 0).1.trans (q 0).1.symm) ((p 0).2.1.trans (q 0).2.1.symm)
      ((p 0).2.2.1.trans (q 0).2.2.1.symm)
      (fun i => (p i).2.2.2.1.trans (q i).2.2.2.1.symm)
      (fun i => (p i).2.2.2.2.trans (q i).2.2.2.2.symm)
  | go w dir t =>
    cases dir <;> simp only [StepAt] at p q <;>
      refine sameView ((p 0).1.trans (q 0).1.symm) ((p 0).2.1.trans (q 0).2.1.symm)
        ((p 0).2.2.1.trans (q 0).2.2.1.symm) ?_ ?_
    · exact fun i => (p i).2.2.2.2.2.trans (q i).2.2.2.2.2.symm
    · intro k
      cases k with
      | zero => exact (p 0).2.2.2.1.trans (q 0).2.2.2.1.symm
      | succ i => exact (p i).2.2.2.2.1.trans (q i).2.2.2.2.1.symm
    · intro k
      cases k with
      | zero => exact (p 0).2.2.2.1.trans (q 0).2.2.2.1.symm
      | succ i => exact (p i).2.2.2.2.1.trans (q i).2.2.2.2.1.symm
    · exact fun i => (p i).2.2.2.2.2.trans (q i).2.2.2.2.2.symm

theorem Correct.unique {n p T} (h : Correct n p T) : T = history (p.table n) := by
  have q := actual n p
  funext t
  induction t with
  | zero =>
    have r := h.1
    have s := q.1
    exact sameView ((r 0).1.trans (s 0).1.symm) ((r 0).2.1.trans (s 0).2.1.symm)
      ((r 0).2.2.1.trans (s 0).2.2.1.symm)
      (fun i => (r i).2.2.2.1.trans (s i).2.2.2.1.symm)
      (fun i => (r i).2.2.2.2.trans (s i).2.2.2.2.symm)
  | succ t ih =>
    have r := h.2 t
    rw [ih] at r
    exact sameStep r (q.2 t)


structure Traces (C : Frame) (T U : Trace) : Prop where
  live : C.Lines (fun t => (T t).live) (fun t => (U t).live)
  state : C.Fn (fun t => (T t).state) (fun t => (U t).state)
  read : C.Lines (fun t => (T t).read) (fun t => (U t).read)
  left : C.Fields (fun t => (T t).left) (fun t => (U t).left)
  right : C.Fields (fun t => (T t).right) (fun t => (U t).right)

variable {C D : Frame} {T U : Trace} {p q : Program} {m n a b i j k l : Nat}

theorem Traces.up (x : C.Traces T U) (s : C.Sub D) : D.Traces T U :=
  ⟨x.live.up s,x.state.up s,x.read.up s,x.left.up s,x.right.up s⟩

theorem Traces.rev (x : C.Traces T U) : C.flip.Traces U T :=
  ⟨x.live.rev,x.state.rev,x.read.rev,x.left.rev,x.right.rev⟩

theorem drawTrace (C : Frame) (h : 8 ≤ C.d) (T : Trace) :
    ∃ D U, C.Sub D ∧ D.d + 5 = C.d ∧ D.Traces T U := by
  obtain ⟨D,q,s,e,v⟩ := C.mapFn h (fun t => (T t).state)
  obtain ⟨E,z,u,r,w⟩ := D.drawLine (by omega) (fun t => (T t).live)
  obtain ⟨F,c,g,i,y⟩ := E.drawLine (by omega) (fun t => (T t).read)
  obtain ⟨G,l,j,k,a⟩ := F.drawField (by omega) (fun t => (T t).left)
  obtain ⟨H,b,o,d,t⟩ := G.drawField (by omega) (fun t => (T t).right)
  exact ⟨H,fun n => ⟨z n,q n,c n,l n,b n⟩,
    (((s.thenSub u).thenSub g).thenSub j).thenSub o,by omega,
    ⟨((w.up g).up j).up o,(((v.up u).up g).up j).up o,(y.up j).up o,a.up o,t⟩⟩

theorem Traces.init (h : C.Traces T U) (d : 4 ≤ C.d) (zero : C.Num 0 0)
    (coord : C.Num k l) (e : InitAt (T 0) k) : InitAt (U 0) l :=
  ⟨(h.live.same d zero).symm.trans e.1,(h.state C.refl d zero zero).mp e.2.1,
    (h.read.same d zero).symm.trans e.2.2.1,(h.left.same d zero coord).symm.trans e.2.2.2.1,
    (h.right.same d zero coord).symm.trans e.2.2.2.2⟩

theorem Traces.current (h : C.Traces T U) (code : C.Programs p q)
    (d : 6 ≤ C.d) (size : C.Num m n) (time : C.Num i j) :
    ∃ D, C.Sub D ∧ D.d + 2 = C.d ∧
      D.Actions (Frame.current m p (T i)) (Frame.current n q (U j)) := by
  obtain ⟨D,s,e,x⟩ := h.state.value time (by omega)
  have y : (T i).live = (U j).live := h.live.same (by omega) time
  have z : (T i).read = (U j).read := h.read.same (by omega) time
  obtain ⟨E,u,r,l⟩ := (code.up s).act (by omega) (s.num size) x (U j).read
  refine ⟨E,s.thenSub u,by omega,?_⟩
  unfold Frame.current
  rw [y,z]
  cases (U j).live with
  | true => exact l
  | false => exact .halt

theorem Traces.step {x y : Action} (h : C.Traces T U) (d : 4 ≤ C.d) (z : C.Num 0 0)
    (t : C.Num i j) (s : C.Num (i+1) (j+1)) (u : C.Num k l)
    (v : C.Num (k+1) (l+1)) (w : C.Actions x y)
    (e : StepAt x (T i) (T (i+1)) k) : StepAt y (U j) (U (j+1)) l := by
  have live : (T (i+1)).live = (U (j+1)).live := h.live.same d s
  have read : (T (i+1)).read = (U (j+1)).read := h.read.same d s
  have lft {a b k l} (g : C.Num a b) (f : C.Num k l) : (T a).left k = (U b).left l :=
    h.left.same d g f
  have rgt {a b k l} (g : C.Num a b) (f : C.Num k l) : (T a).right k = (U b).right l :=
    h.right.same d g f
  cases w with
  | halt =>
    simp only [StepAt] at e ⊢
    exact ⟨live.symm.trans e.1,(h.state C.refl d s z).mp e.2.1,read.symm.trans e.2.2.1,
      (lft s u).symm.trans e.2.2.2.1,(rgt s u).symm.trans e.2.2.2.2⟩
  | go b dir dest =>
    cases dir <;> simp only [StepAt] at e ⊢ <;>
      refine ⟨live.symm.trans e.1,(h.state C.refl d s dest).mp e.2.1,?_⟩
    · rw [read,lft t z,rgt s z,rgt s v,rgt t u,lft s u,lft t v] at e
      exact e.2.2
    · rw [read,rgt t z,lft s z,lft s v,lft t u,rgt s u,rgt t v] at e
      exact e.2.2


theorem Traces.transport (h : C.Traces T U) (code : C.Programs p q)
    (d : 11 ≤ C.d) (size : C.Num m n) (r : Correct m p T) : Correct n q U := by
  obtain ⟨D,s,e,z⟩ := C.playZero (by omega)
  constructor
  · intro l
    obtain ⟨E,k,u,v,c⟩ := D.chooseR (by omega) l
    exact (h.up (s.thenSub u)).init (by omega) (u.num z) c (r.1 k)
  · intro j l
    obtain ⟨E,i,u,v,t⟩ := D.chooseR (by omega) j
    obtain ⟨F,k,g,f,c⟩ := E.chooseR (by omega) l
    obtain ⟨G,o,a,w⟩ := (g.num t).succ (by omega)
    obtain ⟨H,b,x,y⟩ := (o.num c).succ (by omega)
    have base := (((s.thenSub u).thenSub g).thenSub o).thenSub b
    have ti := b.num (o.num (g.num t))
    obtain ⟨J,kj,eq,ac⟩ := (h.up base).current (code.up base) (by omega) (base.num size) ti
    exact (h.up (base.thenSub kj)).step (by omega)
      (kj.num (b.num (o.num (g.num (u.num z))))) (kj.num ti) (kj.num (b.num w))
      (kj.num (b.num (o.num c))) (kj.num y) ac (r.2 i k)

/-- Transfer a whole computation once. Its time horizon is unrestricted. -/
theorem carry {M : Machine} (ok : M ∈ tables m) (size : C.Num m n) (d : 22 ≤ C.d) :
    ∃ D N, C.Sub D ∧ D.d + 11 = C.d ∧ N ∈ tables n ∧ D.Traces (history M) (history N) := by
  obtain ⟨p,rfl⟩ := represents ok
  obtain ⟨E,q,s,e,x⟩ := C.drawProgram (by omega) p
  obtain ⟨F,U,y,z,w⟩ := E.drawTrace (by omega) (history (p.table m))
  have k := s.thenSub y
  have v := w.transport (x.up y) (by omega) (k.num size) (actual m p)
  rw [v.unique] at w
  exact ⟨F,q.table n,k,by omega,q.legal _,w⟩

#print axioms carry

end
end BoardTransfer.Frame
