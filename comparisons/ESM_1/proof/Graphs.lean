import Decisions


/- ExchangeNet -/
namespace Exchanges
open Classical
noncomputable section

abbrev Net := Nat → Nat → Bool

def legal (r : Net) :=
  (∀ i, r i i = false) ∧ (∀ i j, r i j = r j i) ∧
  ∀ i j k, r i j = true → r i k = true → r j k = false

def arcs (r : Net) : List Nat → List Nat → Nat
  | [], _ => 0
  | i::l, b => (b.filter (r i)).length + arcs r l b

def wires (r : Net) (l : List Nat) := arcs r l l / 2

def attainable (P : Nat → Prop) (m : Nat) :=
  ∃ l r, l.Nodup ∧ (∀ i ∈ l, P i) ∧ legal r ∧ wires r l = m

def capacity (P : Nat → Prop) :=
  if h : ∃ m, attainable P m ∧ ∀ t, attainable P t → t ≤ m
  then choose h else 0
end
end Exchanges

/- ExchangeLetters -/
namespace Exchanges
open Classical
noncomputable section

abbrev Item.{i} := (A : Type i) × A

inductive Letter where
  | send (stamp : Nat) (content : Item.{4}) (enclosures : List Letter)

def plain (n : Nat) (a : Item.{4}) := Letter.send n a []

def attach (x : Letter) : Letter → Letter
  | .send n a mail => .send n a (x::mail)

def jot.{i} {A : Type i} (a : A) : Item.{i} := ⟨A,a⟩

def lo (p : Item.{0}) := plain 0 (jot (ULift.up.{4} p))

def mid (p : Item.{1}) := plain 1 (jot (ULift.up.{4} p))

def high (p : Item.{2}) := plain 2 (jot (ULift.up.{4} p))

def top (p : Item.{3}) := plain 3 (jot (ULift.up.{4} p))

def last (p : Item.{4}) := plain 4 p

def address (n : Nat) := lo (jot n)

structure Parcel.{i} where
  contents : Item.{i}
  history : List contents.1
  output : Type i
  reader : contents.1 → output
  spare : Type i

structure Drawer where
  id : Letter
  credit : Nat
  first : Parcel.{0}
  second : Parcel.{1}
  third : Parcel.{2}
  fourth : Parcel.{3}

abbrev Tray := Bool → Drawer

abbrev Slot := Fin 20

structure Office where
  slot : Slot → Letter
  tray : Tray

def dummy.{i} : Parcel.{i} :=
  ⟨⟨ULift.{i} Nat,ULift.up 0⟩,[],ULift.{i} Nat,id,ULift.{i} Nat⟩

def start (i : Nat) : Office :=
  ⟨fun _ => address i,fun _ => ⟨address 0,0,dummy,dummy,dummy,dummy⟩⟩
end
end Exchanges

/- ExchangeInstruments -/
namespace Exchanges
open Classical
noncomputable section

abbrev Lens := Tray → Letter

def sides := [false,true]

def amounts (x y : Nat) :=
  [x,y,0,x+y,x*y,x/y,x%y,x-y,x^y,x+1,1,x+y+1,x*y+1]

def labels (s t : Drawer) :=
  [s.id,attach s.id t.id,t.id] ++ (amounts s.credit t.credit).map address

def fixed : List Letter :=
  [lo (jot True),lo (jot False),lo (jot true),lo (jot false),lo (jot ()),
   mid (jot Unit),mid (jot Bool),mid (jot Prop),mid (jot Nat),mid (jot Int),
   high (jot Item.{0}),top (jot Item.{1}),last (jot Item.{2}),
   high (jot Type),top (jot (Type 1)),last (jot (Type 2))]

def contents.{i} (p q : Parcel.{i}) : List Item.{i} :=
  let x := p.contents.2
  let y := q.contents.2
  let z := p.reader x
  [p.contents,jot p.history,jot (x::p.history),jot p.reader,jot z,
   jot (x,y),jot (z,y),jot (fun _ : p.contents.1 => x),
   jot ([] : List p.spare),jot (x,p.history),jot (z,q.reader y),jot (x,z)]

def shapes.{i} (p q : Parcel.{i}) : List (Type i) :=
  let a := p.contents.1
  let b := p.spare
  [a,b,p.output,a × b,List a,List b,b × q.spare,b → q.spare,a → q.output,b → a]

def survey.{i} (f : Item.{i} → Letter) (g : Item.{i+1} → Letter)
    (p q : Parcel.{i}) :=
  (shapes p q).map (fun a => g (jot a)) ++
  (contents p q).flatMap (fun a => [f a,g (jot a)])

def upstairs.{i,j} (f : Item.{max i j} → Letter) (g : Item.{max i j+1} → Letter)
    (p q : Parcel.{i}) :=
  (contents p q).map (fun x => f (jot (ULift.up.{j} x.2))) ++
  (shapes p q).map (fun a => g (jot (ULift.{j} a)))

def scans (r : Drawer → Drawer → List Letter) (width : Nat) : List Lens :=
  sides.flatMap fun b => sides.flatMap fun c =>
    (List.range width).map fun i tray => ((r (tray b) (tray c))[i]?).getD (address 0)

def sectionView.{i} (slot : Drawer → Parcel.{i}) (cmd : Parcel.{i} → Parcel.{i} → List Letter) (n) :=
  scans (fun x y => cmd (slot x) (slot y)) n

def lenses :=
  fixed.map (fun p _ => p) ++ scans labels 16 ++
  sectionView Drawer.first (survey lo mid) 34 ++
  sectionView Drawer.second (survey mid high) 34 ++
  sectionView Drawer.third (survey high top) 34 ++
  sectionView Drawer.fourth (survey top last) 34 ++
  sectionView Drawer.first (upstairs.{0,0} lo mid) 22 ++
  sectionView Drawer.first (upstairs.{0,1} mid high) 22 ++
  sectionView Drawer.second (upstairs.{1,1} mid high) 22 ++
  sectionView Drawer.first (upstairs.{0,2} high top) 22 ++
  sectionView Drawer.second (upstairs.{1,2} high top) 22 ++
  sectionView Drawer.third (upstairs.{2,2} high top) 22 ++
  sectionView Drawer.first (upstairs.{0,3} top last) 22 ++
  sectionView Drawer.second (upstairs.{1,3} top last) 22 ++
  sectionView Drawer.third (upstairs.{2,3} top last) 22 ++
  sectionView Drawer.fourth (upstairs.{3,3} top last) 22
end
end Exchanges

/- ExchangeColours -/
namespace Exchanges
open Classical
noncomputable section

abbrev Test := Office → Prop

abbrev Direction := Option Slot

def read (l : List Test) (s : Office) := l.filter (fun f => decide (f s))

def sublists : List Test → List (List Test)
  | [] => [[]]
  | a::l => sublists l ++ (sublists l).map (a :: ·)

def slots := List.finRange 20

def checks : List Test :=
  slots.flatMap fun i =>
    (lenses.map fun f s => s.slot i = f s.tray) ++
    (slots.flatMap fun j =>
      (fun s => s.slot i = s.slot j) ::
      (slots.map fun k s => s.slot i = attach (s.slot j) (s.slot k)))

def move (d : Direction) (x y : Office) :=
  (∀ i, some i ≠ d → x.slot i = y.slot i) ∧ (none ≠ d → x.tray = y.tray)

def hits (l : List Test) (c : List Test) (d : Direction) (s t : Office) :=
  move d s t ∧ read l t = c

def refine (l : List Test) : List Test :=
  l ++ (none :: slots.map some).flatMap fun d =>
    (sublists l).flatMap fun c =>
      [(fun s => ∃ t, hits l c d s t),
       (fun s => ∃ t u, t ≠ u ∧ hits l c d s t ∧ hits l c d s u)]

def tests : Nat → List Test
  | 0 => checks
  | n+1 => refine (tests n)

def hue (k : Nat) (s : Office) := read (tests k) s

/-- One round per Boolean function of eighteen bits. -/
def rounds := 2^(2^18)

def eligible (i : Nat) := ∃ m, ∀ j, hue rounds (start j) = hue rounds (start i) → j < m

def total := capacity eligible
end
end Exchanges

/- ColorWires -/
namespace TreeColors

noncomputable def hundredSecondEntry := Exchanges.total
end TreeColors

/- ExchangeArcs -/
namespace Exchanges
open Classical
noncomputable section
variable {r : Net}

theorem head (g : legal r) (b : List Nat) (j) (l) :
    arcs r b (j::l) = (b.filter (r j)).length + arcs r b l := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    rw [arcs,arcs,ih,List.filter_cons,List.filter_cons,g.2.1 i j]
    cases r j i <;> simp <;> omega

theorem reverse (g : legal r) (b l) : arcs r b l = arcs r l b := by
  induction b with
  | nil =>
    induction l with
    | nil => rfl
    | cons i l ih => simp [arcs,← ih]
  | cons i b ih => rw [arcs,head g l,ih]

theorem splitBy (r : Net) (a b) (test : Nat → Bool) :
    arcs r a b = arcs r (a.filter test) b + arcs r (a.filter fun i => !test i) b := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [arcs,ih,List.filter_cons,List.filter_cons]
    cases test i <;> simp [arcs] <;> omega

theorem vacant {a b : List Nat} (e : ∀ i ∈ a, ∀ j ∈ b, r i j = false) :
    arcs r a b = 0 := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have t : b.filter (r i) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j d
      obtain ⟨m,h⟩ := List.mem_filter.mp d
      rw [e i List.mem_cons_self j m] at h
      contradiction
    rw [arcs,t,ih (fun j m => e _ (List.mem_cons_of_mem _ m))]
    rfl

theorem full {a b : List Nat} (e : ∀ i ∈ a, ∀ j ∈ b, r i j = true) :
    arcs r a b = a.length * b.length := by
  induction a with
  | nil => simp [arcs]
  | cons i a ih =>
    have u : b.filter (r i) = b := List.filter_eq_self.mpr (e i List.mem_cons_self)
    rw [arcs,u,ih (fun j m => e _ (List.mem_cons_of_mem _ m)),List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem ceiling (r : Net) {a b : List Nat} {d}
    (h : ∀ i ∈ a, (b.filter (r i)).length ≤ d) :
    arcs r a b ≤ a.length * d := by
  induction a with
  | nil => simp [arcs]
  | cons i a ih =>
    rw [arcs,List.length_cons,Nat.succ_mul,Nat.add_comm _ d]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j k => h j (List.mem_cons_of_mem _ k))

theorem balance (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter (fun i => !p i)).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases u : p i <;> simp [u] <;> omega
end
end Exchanges

/- ExchangeMantel -/
namespace Exchanges
open Classical
noncomputable section

def quarter (n : Nat) := n*n/4

theorem square (a b : Nat) : a*b ≤ quarter (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (a + (a + d)) * (a + (a + d)) = a*(a+d)*4 + d*d by grind]
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show (b+d+b)*(b+d+b) = (b+d)*b*4 + d*d by grind]
  omega

theorem middle (n : Nat) : quarter n = n/2 * (n-n/2) := by
  unfold quarter
  have step (a d : Nat) (h : d ≤ 1) (u : n = a+a+d) : n*n/4 = n/2*(n-n/2) := by
    rw [show n/2 = a by omega,show n-a = a+d by omega]
    rw [show n*n = a*(a+d)*4+d*d by rw [u];grind]
    have t : d*d ≤ 1 := Nat.mul_le_mul h h
    omega
  exact step (n/2) (n%2) (by omega) (by omega)

theorem peak (l : List Nat) (f : Nat → Nat) (b : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, f j ≤ f i := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases e : l = []
    · subst l;exact ⟨i,by simp,by simp⟩
    obtain ⟨j,t,u⟩ := ih e
    rcases Nat.le_total (f i) (f j) with k|k
    · exact ⟨j,List.mem_cons_of_mem _ t,by
        intro x p
        rcases List.mem_cons.mp p with rfl|a
        · exact k
        exact u _ a⟩
    exact ⟨i,List.mem_cons_self,by
      intro x p
      rcases List.mem_cons.mp p with rfl|a
      · exact Nat.le_refl _
      exact Nat.le_trans (u x a) k⟩

theorem mantel {r : Net} (g : legal r) (l : List Nat) : wires r l ≤ quarter l.length := by
  by_cases b : l = []
  · subst l;simp [wires,arcs]
  obtain ⟨i,_,e⟩ := peak l (fun a => (l.filter (r a)).length) b
  let u := l.filter (r i)
  let v := l.filter (fun j => !r i j)
  have empty : arcs r u u = 0 := vacant fun j x k y =>
    g.2.2 i j k (List.mem_filter.mp x).2 (List.mem_filter.mp y).2
  have count : arcs r v l ≤ v.length * u.length := ceiling r fun j y =>
    e j (List.mem_filter.mp y).1
  have f : arcs r u l = arcs r v u := by
    rw [reverse g,splitBy _ _ _ (r i)]
    exact (congrArg (· + arcs r v u) empty).trans (Nat.zero_add _)
  have a : arcs r v l = arcs r v u + arcs r v v := by
    rw [reverse g,splitBy _ _ _ (r i)]
    exact congrArg (· + arcs r v v) (reverse g u v)
  have k : v.length * u.length ≤ quarter l.length := by
    have y : u.length + v.length = l.length := balance _ _
    exact Nat.mul_comm _ _ ▸ (y ▸ square u.length v.length)
  unfold wires
  have z : arcs r l l = arcs r u l + arcs r v l := splitBy _ _ _ (r i)
  omega
end
end Exchanges

/- ExchangeCut -/
namespace Exchanges
open Classical
noncomputable section

def cross (a : List Nat) : Net := fun i j => decide ((i ∈ a) ≠ (j ∈ a))

theorem legalCross (a) : legal (cross a) := by
  refine ⟨fun i => by simp [cross],fun i j => by
    by_cases f : i ∈ a <;> by_cases g : j ∈ a <;> simp [cross,f,g],?_⟩
  intro i j k
  by_cases x : i ∈ a <;> by_cases y : j ∈ a <;> by_cases z : k ∈ a <;> simp [cross,x,y,z]

theorem glue (r : Net) (a b l) : arcs r (a++b) l = arcs r a l + arcs r b l := by
  induction a with
  | nil => simp [arcs]
  | cons i a ih => simp [arcs,ih,Nat.add_assoc]

theorem cost {a b : List Nat} (h : (a++b).Nodup) :
    wires (cross a) (a++b) = a.length * b.length := by
  have d (x) (t : x ∈ b) : x ∉ a := fun p => (List.nodup_append.mp h).2.2 x p x t rfl
  have x : arcs (cross a) a a = 0 := vacant fun _ i _ j => by simp [cross,i,j]
  have y : arcs (cross a) b b = 0 := vacant fun _ i _ j => by simp [cross,d _ i,d _ j]
  have z : arcs (cross a) a b = a.length*b.length := full fun _ i _ j => by simp [cross,i,d _ j]
  have s := legalCross a
  rw [wires,glue,reverse s a (a++b),reverse s b (a++b),glue,glue,x,y,reverse s b a,z]
  omega

theorem split (l : List Nat) (h : l.Nodup) :
    ∃ r, legal r ∧ wires r l = quarter l.length := by
  let a := l.take (l.length/2)
  let b := l.drop (l.length/2)
  have w : a ++ b = l := List.take_append_drop _ _
  refine ⟨cross a,legalCross a,?_⟩
  have t : (a++b).Nodup := w.symm ▸ h
  have u := cost t
  rw [w] at u
  rw [u,middle]
  simp [a,b,Nat.div_le_self]

theorem found {P : Nat → Prop} {l : List Nat} (u : l.Nodup)
    (v : ∀ i, i ∈ l ↔ P i) :
    attainable P (quarter l.length) ∧ ∀ t, attainable P t → t ≤ quarter l.length := by
  obtain ⟨r,g,w⟩ := split l u
  refine ⟨⟨l,r,u,fun i x => (v i).mp x,g,w⟩,?_⟩
  rintro _ ⟨b,s,f,e,p,rfl⟩
  have t : b.length ≤ l.length := f.length_le_of_subset fun {i} h => (v i).mpr (e _ h)
  exact Nat.le_trans (mantel p b) (Nat.div_le_div_right (Nat.mul_le_mul t t))

theorem optimal {P : Nat → Prop} {l : List Nat} (u : l.Nodup) (v : ∀ i, i ∈ l ↔ P i) :
    capacity P = quarter l.length := by
  have t := found u v
  have z : ∃ m, attainable P m ∧ ∀ r, attainable P r → r ≤ m := ⟨_,t⟩
  rw [capacity,dite_eq_left z]
  exact Nat.le_antisymm (t.2 _ (choose_spec z).1) ((choose_spec z).2 _ t.1)
end
end Exchanges

/- ExchangeFinite -/
namespace Exchanges
open Classical
noncomputable section
attribute [local irreducible] rounds lenses checks

theorem keepRead (l : List Test) (s : Office) : read l s ∈ sublists l := by
  induction l with
  | nil => simp [read,sublists]
  | cons a l ih =>
    rw [sublists,List.mem_append]
    by_cases e : a s
    · right;exact List.mem_map.mpr ⟨_,ih,by simp [read,e]⟩
    left
    simpa [read,e] using ih

def bounded (c : List Test) := ∃ m, ∀ j, hue rounds (start j) = c → j < m

theorem uniform (l : List (List Test)) :
    ∃ b, ∀ c ∈ l, bounded c → ∀ j, hue rounds (start j) = c → j < b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons c l ih =>
    obtain ⟨b,h⟩ := ih
    by_cases a : bounded c
    · obtain ⟨d,k⟩ := a
      refine ⟨b+d,?_⟩
      intro e u s j p
      rcases List.mem_cons.mp u with rfl|f
      · exact Nat.lt_of_lt_of_le (k j p) (Nat.le_add_left _ _)
      exact Nat.lt_of_lt_of_le (h e f s j p) (Nat.le_add_right _ _)
    refine ⟨b,?_⟩
    intro e u s
    rcases List.mem_cons.mp u with rfl|v
    · contradiction
    exact h e v s

theorem listAll : ∃ l : List Nat, l.Nodup ∧ ∀ i, i ∈ l ↔ eligible i := by
  obtain ⟨n,h⟩ := uniform (sublists (tests rounds))
  refine ⟨(List.range n).filter (fun i => decide (eligible i)),List.nodup_range.filter _,?_⟩
  intro i
  rw [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun a => ⟨h _ (keepRead _ _) a i rfl,a⟩⟩

theorem best : attainable eligible total ∧ ∀ t, attainable eligible t → t ≤ total := by
  obtain ⟨l,u,a⟩ := listAll
  rw [total,optimal u a]
  exact found u a

theorem certified {n : Nat} (a : ∀ i, i < n → eligible i) : quarter n ≤ total := by
  have k : ∀ i ∈ List.range n, eligible i := fun i c => a i (List.mem_range.mp c)
  obtain ⟨r,g,h⟩ := split (List.range n) List.nodup_range
  rw [List.length_range] at h
  exact best.2 _ ⟨_,_,List.nodup_range,k,g,h⟩
end
end Exchanges

/- ExchangeMatch -/
namespace Exchanges
open Classical
noncomputable section
attribute [local irreducible] rounds lenses checks
variable {x y : Office} {n k : Nat}

theorem readEq {l : List Test} (e : read l x = read l y) {f} (b : f ∈ l) :
    f x ↔ f y := by
  have a : f ∈ read l x ↔ f ∈ read l y := by rw [e]
  simpa [read,b] using a

theorem previous (e : hue (n+1) x = hue (n+1) y) : hue n x = hue n y := by
  apply List.filter_congr
  intro f h
  simp only [decide_eq_decide]
  exact readEq (l:=refine (tests n)) e (List.mem_append_left _ h)

theorem earlier (e : hue k x = hue k y) (a : n ≤ k) : hue n x = hue n y := by
  induction a with
  | refl => exact e
  | step _ ih => exact ih (previous e)

theorem step (e : hue (n+1) x = hue (n+1) y) {d : Direction} {z}
    (h : move d x z) : ∃ t, move d y t ∧ hue n z = hue n t := by
  let f : Test := fun s => ∃ t, hits (tests n) (hue n z) d s t
  have b : d ∈ none :: slots.map some := by
    cases d with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have u : f ∈ refine (tests n) := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,b,List.mem_flatMap.mpr ⟨_,keepRead (tests n) z,
      List.mem_cons_self⟩⟩)
  obtain ⟨t,v,w⟩ := (readEq e u).mp ⟨z,h,rfl⟩
  exact ⟨t,v,w.symm⟩

theorem initial (e : hue n x = hue n y) {f} (h : f ∈ checks) : f x ↔ f y :=
  readEq (l:=checks) (earlier e (Nat.zero_le n)) h
end
end Exchanges

/- ExchangePath -/
namespace Exchanges
open Classical
noncomputable section
attribute [local irreducible] rounds lenses checks
variable {s t x y z : Office} {n : Nat}

theorem atLens (e : hue n s = hue n t) {f} (h : f ∈ lenses) (i : Slot) :
    s.slot i = f s.tray ↔ t.slot i = f t.tray :=
  initial (f:=fun u => u.slot i = f u.tray) e (by
    unfold checks
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_left _
      (List.mem_map.mpr ⟨_,h,rfl⟩)⟩)

theorem agrees (e : hue n s = hue n t) (i j : Slot) :
    s.slot i = s.slot j ↔ t.slot i = t.slot j :=
  initial (f:=fun u => u.slot i = u.slot j) e (by
    unfold checks
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_cons_self⟩)⟩)

theorem attached (e : hue n s = hue n t) (i j k : Slot) :
    s.slot i = attach (s.slot j) (s.slot k) ↔ t.slot i = attach (t.slot j) (t.slot k) :=
  initial (f:=fun u => u.slot i = attach (u.slot j) (u.slot k)) e (by
    unfold checks
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)⟩)⟩)

def away (l : List Direction) (x y : Office) :=
  (∀ i, some i ∉ l → x.slot i = y.slot i) ∧ (none ∉ l → x.tray = y.tray)

def change (d : Direction) (x y : Office) : Office :=
  ⟨fun i => if some i = d then y.slot i else x.slot i, if none = d then y.tray else x.tray⟩

theorem changeOne (d x y) : move d x (change d x y) :=
  ⟨fun i h => by simp [change,h],fun h => by simp [change,h]⟩

theorem uncons {l d} (a : away (d::l) x y) : away l (change d x y) y := by
  constructor
  · intro i h
    by_cases b : some i = d
    · simp [change,b]
    simpa [change,b] using a.1 i (by simp only [List.mem_cons,not_or];exact ⟨b,h⟩)
  intro h
  by_cases b : (none : Direction) = d
  · simp [change,b]
  simpa [change,b] using a.2 (by simp only [List.mem_cons,not_or];exact ⟨b,h⟩)

theorem follow (l : List Direction) (e : hue (n+l.length) x = hue (n+l.length) y)
    (a : away l x z) : ∃ w, away l y w ∧ hue n z = hue n w := by
  induction l generalizing x y with
  | nil =>
    have b := funext fun i => a.1 i (by simp)
    have g : x = z := by
      have c := a.2 (by simp)
      cases x;cases z;simp_all
    subst z
    exact ⟨y,⟨fun _ _=>rfl,fun _=>rfl⟩,e⟩
  | cons d l ih =>
    obtain ⟨t,u,v⟩ := step (n:=n+l.length) e (changeOne d x z)
    obtain ⟨w,b,q⟩ := ih v (uncons a)
    refine ⟨w,⟨?_,?_⟩,q⟩
    · intro i h
      simp only [List.mem_cons,not_or] at h
      exact (u.1 _ h.1).trans (b.1 _ h.2)
    intro h
    simp only [List.mem_cons,not_or] at h
    exact (u.2 h.1).trans (b.2 h.2)
end
end Exchanges

/- ExchangeCodec -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Key fuse symbol realize unique)
open Caucus (Dossier bond code)

def post (k : Key) := k.val Letter (fun a => plain a.1 a.2) attach

def unpack : Letter → Dossier :=
  Letter.rec (motive_1:=fun _ => Dossier) (motive_2:=fun _ => Dossier → Dossier)
    (fun n a _ f => f (code (n,a))) id (fun _ _ x h t => bond x (h t))

theorem unpacked (x y) : unpack (attach x y) = bond (unpack x) (unpack y) := by
  cases y
  rfl

theorem injective {k t} (h : post k = post t) : k = t := by
  have e (a : Key) : unpack (post a) = realize a :=
    a.property Letter Dossier (fun c => plain c.1 c.2) code attach bond unpack
      (fun _ => rfl) unpacked
  exact unique ((e k).symm.trans ((congrArg unpack h).trans (e t)))

theorem letterKey (s : Letter) : ∃ k, post k = s :=
  Letter.rec (motive_1:=fun t => ∃ k, post k = t)
    (motive_2:=fun l => ∀ n a, ∃ k, post k = Letter.send n a l)
    (fun n a _ f => f n a)
    (fun n a => ⟨symbol (n,a),rfl⟩)
    (fun x l p q n a => by
      obtain ⟨u,e⟩ := p
      obtain ⟨v,t⟩ := q n a
      exact ⟨fuse u v,show attach (post u) (post v) = _ from by rw [e,t];rfl⟩) s

def send (x : Letter) := choose (letterKey x)

@[simp] theorem receive (x : Letter) : post (send x) = x := choose_spec (letterKey x)

@[simp] theorem mutualKey (k : Key) : send (post k) = k := injective (receive _)

@[simp] theorem numeral (i) : post (Parity.natKey i) = address i := rfl

@[simp] theorem parcelKey (i) : send (address i) = Parity.natKey i := injective (receive _)

@[simp] theorem fused (i j : Key) : post (fuse i j) = attach (post i) (post j) := rfl
end
end Exchanges

/- ExchangeTray -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Sample Probe Channel)

def part.{i} (p : Parcel.{i}) : Channel.{i} :=
  ⟨p.contents.1,p.output,p.contents.2,p.history,p.reader,p.spare⟩

def fromPart.{i} (s : Channel.{i}) : Parcel.{i} :=
  ⟨jot s.atNow,s.earlier,s.dst,s.arrow,s.extra⟩

def packet (w : Tray) : Sample :=
  ⟨fun b => send (w b).id,fun b => (w b).credit,
   fun b => part (w b).first,fun b => part (w b).second,
   fun b => part (w b).third,fun b => part (w b).fourth⟩

def store (s : Sample) : Tray := fun b =>
  ⟨post (s.key b),s.count b,fromPart (s.u b),fromPart (s.v b),
   fromPart (s.w b),fromPart (s.z b)⟩

@[simp] theorem packed (s : Sample) : packet (store s) = s := by
  simp only [packet,store,mutualKey]
  rfl

def lens (p : Probe) : Lens := fun w => post (p (packet w))

def includes (a : List Probe) (b : List Lens) := ∀ f ∈ a, lens f ∈ b

theorem includes.sum {a b c d} (h : includes a c) (e : includes b d) :
    includes (a++b) (c++d) := by
  intro x w
  rcases List.mem_append.mp w with l | r
  · exact List.mem_append_left _ (h x l)
  exact List.mem_append_right _ (e x r)

abbrev Place := Bool × Nat

def pick (r : Drawer → Drawer → List Letter) (p : Place) : Lens := fun t =>
  ((r (t p.1) (t (!p.1)))[p.2]?).getD (address 0)

def both (l : List Nat) : List Place :=
  l.map (false,·) ++ l.map (true,·)

theorem picked {r n} {p : Place} (h : p.2 < n) : pick r p ∈ scans r n := by
  have a (b : Bool) : b ∈ sides := by cases b <;> simp [sides]
  exact List.mem_flatMap.mpr ⟨_,a p.1,List.mem_flatMap.mpr
    ⟨_,a (!p.1),List.mem_map.mpr ⟨_,List.mem_range.mpr h,rfl⟩⟩⟩

theorem indexSet {l : List Probe} {r n} (positions : List Place) (m : ∀ p ∈ positions, p.2 < n)
    (e : l.map lens = positions.map (pick r)) : includes l (scans r n) := by
  intro f b
  have t := List.mem_map_of_mem (f:=lens) b
  rw [e] at t
  obtain ⟨p,h,y⟩ := List.mem_map.mp t
  rw [← y]
  exact picked (m p h)
end
end Exchanges

/- ExchangeView -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Key probes observations raised Stereo Sample)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev ordinary :=
  both [10,18,16,24,12,14,26,20,22] ++ both [11,19,17,25,13,15,27,21,23] ++
  both [0,2,1,5,6,7,8]

abbrev higher := both [12,14,13,17,18,19,20] ++ both [0,4,3,7,1,2,8,5,6]

theorem direct.{i} (s : Sample → Stereo.{i}) (p : Drawer → Parcel.{i})
    (e : ∀ t b, s (packet t) b = part (p (t b)))
    (f : Item.{i} → Key) (g : Item.{i+1} → Key) :
    includes (probes (observations f (fun a => g (jot a)) (fun x => g (jot x))) 50 s)
      (sectionView p (survey (post ∘ f) (post ∘ g)) 34) := by
  apply indexSet ordinary
  · decide
  change _ = List.map (pick _) ordinary
  have q (t) : s (packet t) = fun b => part (p (t b)) := funext (e _)
  simp only [probes,List.map_map,Function.comp_def]
  unfold lens
  simp only [q]
  rfl

theorem raisedView.{i,j} (s : Sample → Stereo.{i}) (p : Drawer → Parcel.{i})
    (e : ∀ t b, s (packet t) b = part (p (t b)))
    (f : Item.{max i j} → Key) (g : Item.{max i j+1} → Key) :
    includes (probes (raised.{i,j} f (fun a => g (jot a))) 32 s)
      (sectionView p (upstairs.{i,j} (post ∘ f) (post ∘ g)) 22) := by
  apply indexSet higher
  · decide
  have q (t) : s (packet t) = fun b => part (p (t b)) := funext (e _)
  simp only [probes,List.map_map,Function.comp_def]
  unfold lens
  simp only [q]
  rfl
end
end Exchanges

/- ExchangeBasics -/
namespace Exchanges
open Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev stems : List Place :=
  [(false,0),(false,2),(false,5),(false,13),(false,3),(false,4),(false,12),(true,12),
   (false,6),(false,7),(false,10),(true,10),(false,11),(true,11),
   (false,8),(true,8),(false,9),(true,9)]

abbrev tags : List Nat := [4,3,2,1,0,5,8,6,7,9,13,14,15,10,11,12]

def const (i : Nat) : Lens := fun _ => (fixed[i]?).getD (address 0)

theorem constAt {i} (h : i < fixed.length) : const i ∈ fixed.map (fun p _ => p) := by
  refine List.mem_map.mpr ⟨_,List.getElem_mem h,?_⟩
  funext t
  simp [const,h]

theorem roots : includes (Parity.probes Parity.basis 34 id)
    (fixed.map (fun p _ => p) ++ scans labels 16) := by
  have a : (Parity.probes Parity.basis 34 id).map lens =
      stems.map (pick labels) ++ tags.map const := by
    change (fun t : Tray => post (send (t false).id)) ::
      (fun t : Tray => post (send (t true).id)) ::
      ((List.range 34).drop 2).map (fun i => lens (fun s =>
        ((Parity.basis s)[i]?).getD (Parity.natKey 0))) = _
    simp only [receive]
    rfl
  intro f b
  have t := List.mem_map_of_mem (f:=lens) b
  rw [a] at t
  rcases List.mem_append.mp t with u|u
  · have h : ∀ p ∈ stems, p.2 < 16 := by decide
    obtain ⟨p,k,v⟩ := List.mem_map.mp u
    rw [← v]
    exact List.mem_append_right _ (picked (h _ k))
  have h : ∀ i ∈ tags, i < fixed.length := by decide
  obtain ⟨i,k,v⟩ := List.mem_map.mp u
  rw [← v]
  exact List.mem_append_left _ (constAt (h _ k))
end
end Exchanges

/- ExchangeAlignment -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Sample t0 t1 t2 t3)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4096 in
theorem allInstruments : includes Parity.instruments lenses :=
  ((((((((((((((roots.sum
    (direct Sample.u Drawer.first (fun _ _ => rfl) t0 t1)).sum
    (direct Sample.v Drawer.second (fun _ _ => rfl) t1 t2)).sum
    (direct Sample.w Drawer.third (fun _ _ => rfl) t2 t3)).sum
    (direct Sample.z Drawer.fourth (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{0,0} Sample.u Drawer.first (fun _ _ => rfl) t0 t1)).sum
    (raisedView.{0,1} Sample.u Drawer.first (fun _ _ => rfl) t1 t2)).sum
    (raisedView.{1,1} Sample.v Drawer.second (fun _ _ => rfl) t1 t2)).sum
    (raisedView.{0,2} Sample.u Drawer.first (fun _ _ => rfl) t2 t3)).sum
    (raisedView.{1,2} Sample.v Drawer.second (fun _ _ => rfl) t2 t3)).sum
    (raisedView.{2,2} Sample.w Drawer.third (fun _ _ => rfl) t2 t3)).sum
    (raisedView.{0,3} Sample.u Drawer.first (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{1,3} Sample.v Drawer.second (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{2,3} Sample.w Drawer.third (fun _ _ => rfl) t3 (Parity.tag 4))).sum
    (raisedView.{3,3} Sample.z Drawer.fourth (fun _ _ => rfl) t3 (Parity.tag 4)))

abbrev Layout := Parity.Port → Slot

def faithful (e : Layout) := ∀ i j, e i = e j → i = j

def showAt (e : Layout) (x : Office) : Parity.Point :=
  (fun i => send (x.slot (e i)),packet x.tray)

def valid (n : Nat) (p : Parity.Tensor) := ∀ (e : Layout), faithful e →
  ∀ x y, hue n x = hue n y → (p (showAt e x) ↔ p (showAt e y))

theorem test {f} (u : Parity.elementary f) : valid 0 f := by
  intro e _ x y h
  rcases u with ⟨i,g,t,rfl⟩|⟨i,j,rfl⟩|⟨i,j,k,rfl⟩
  · have q := atLens h (allInstruments _ t) (e i)
    exact ⟨fun v => injective ((receive _).trans ((q.mp ((receive _).symm.trans
      (congrArg post v))))),fun v => injective ((receive _).trans ((q.mpr ((receive _).symm.trans
      (congrArg post v)))))⟩
  · unfold Parity.agree showAt
    exact ⟨fun v => congrArg send ((agrees h (e i) (e j)).mp (by simpa using congrArg post v)),
      fun v => congrArg send ((agrees h (e i) (e j)).mpr (by simpa using congrArg post v))⟩
  have u := attached h (e i) (e j) (e k)
  constructor
  · intro a
    apply injective
    simpa only [Parity.joined,showAt,fused,receive] using
      u.mp (by simpa only [Parity.joined,showAt,fused,receive] using congrArg post a)
  intro a
  apply injective
  simpa only [Parity.joined,showAt,fused,receive] using
    u.mpr (by simpa only [Parity.joined,showAt,fused,receive] using congrArg post a)
end
end Exchanges

/- ExchangeZone -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Port Point parallel)
attribute [local irreducible] rounds lenses checks Parity.depth

def routes (e : Layout) (axes : List Port) (v : Bool) : List Direction :=
  ((List.finRange 17).filter (fun i => decide (i ∈ axes))).map (some ∘ e) ++
    if v then [none] else []

theorem lengthRoutes (e a v) : (routes e a v).length ≤ 18 := by
  unfold routes
  rw [List.length_append,List.length_map]
  have h := List.length_filter_le (fun i => decide (i ∈ a)) (List.finRange 17)
  rw [List.length_finRange] at h
  cases v <;> simp <;> omega

def locate (e : Layout) (x : Office) (p : Point) : Office :=
  ⟨fun i => if h : ∃ j, e j = i then post (p.1 (choose h)) else x.slot i,store p.2⟩

@[simp] theorem stored (x : Tray) : store (packet x) = x := by
  funext i
  simp only [store,packet,receive]
  rfl

theorem located {e : Layout} (a : faithful e) (x p) :
    showAt e (locate e x p) = p := by
  apply Prod.ext
  · funext i
    have j : ∃ k, e k = e i := ⟨i,rfl⟩
    simp only [showAt,locate,dite_eq_left j,mutualKey,a _ _ (choose_spec j)]
  exact packed _

theorem permitted {e x p axes v} (a : parallel axes v (showAt e x) p) :
    away (routes e axes v) x (locate e x p) := by
  constructor
  · intro i b
    simp only [locate]
    split
    · rename_i h
      have k : choose h ∉ axes := by
        intro w
        exact b (List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨List.mem_finRange _,decide_eq_true w⟩,congrArg some (choose_spec h)⟩))
      rw [← a.1 _ k]
      simp only [showAt,choose_spec h,receive]
    rfl
  intro b
  have w : v = false := by cases v <;> simp_all [routes]
  rw [locate,← a.2 w]
  exact (stored _).symm

theorem back {e x y axes v} (u : faithful e) (a : away (routes e axes v) x y) :
    parallel axes v (showAt e x) (showAt e y) := by
  constructor
  · intro i b
    apply congrArg send
    apply a.1
    intro z
    rcases List.mem_append.mp z with c|c
    · obtain ⟨j,t,q⟩ := List.mem_map.mp c
      have g : j = i := u _ _ (Option.some.inj q)
      exact b (g ▸ of_decide_eq_true (List.mem_filter.mp t).2)
    cases v <;> simp at c
  intro z
  exact congrArg packet (a.2 (by simp [routes,z]))
end
end Exchanges

/- ExchangeSim -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Port Point parallel shadow pool ring)
attribute [local irreducible] rounds lenses checks Parity.depth

theorem closed {n} {F : Parity.Family} (w : ∀ f, F f → valid n f) {p} (a : ring F p) : valid n p := by
  induction a with
  | one => exact fun _ _ _ _ _ => Iff.rfl
  | atom v => exact w _ v
  | add _ _ u v =>
    intro e t x y h
    simp only [u e t x y h,v e t x y h]
  | mul _ _ u v =>
    intro e t x y h
    exact and_congr (u e t x y h) (v e t x y h)

theorem carry {n p} (a : valid n p) {l v} {e : Layout} (u : faithful e)
    {x y} (h : hue (n+18) x = hue (n+18) y) :
    shadow l v p (showAt e x) → shadow l v p (showAt e y) := by
  rintro ⟨z,q,b⟩
  obtain ⟨t,d,k⟩ := follow (routes e l v)
    (earlier h (Nat.add_le_add_left (lengthRoutes e l v) n)) (permitted q)
  exact ⟨_,back u d,(a e u _ _ k).mp (by rw [located u];exact b)⟩

theorem translation {n p} (a : pool n p) : valid (18*n) p := by
  induction n generalizing p with
  | zero => exact closed (fun _ h => test h) a
  | succ n ih =>
    change ring (fun p => ∃ a b f, pool n f ∧ p = shadow a b f) p at a
    rw [Nat.mul_succ]
    apply closed _ a
    rintro _ ⟨_,_,_,v,rfl⟩
    exact fun _ u _ _ h => ⟨carry (ih v) u h,carry (ih v) u h.symm⟩

/-- An office has room to keep the test address while inspecting
a different address on every slot of a seventeen-port layout. -/
def front (p : Port) : Slot := ⟨p.val,by omega⟩

def rear (p : Port) : Slot := ⟨p.val+1,by omega⟩

theorem frontOk : faithful front := by
  intro i j h
  exact Fin.ext (congrArg (fun t : Slot => t.val) h)

theorem rearOk : faithful rear := by
  intro i j h
  exact Fin.ext (Nat.succ.inj (congrArg (fun t : Slot => t.val) h))

set_option exponentiation.threshold 262144 in
theorem allowance : 18 * Parity.depth + 18 ≤ rounds := by
  have fit (m d : Nat) (w : m + 6 ≤ d) : 18 * 2^m + 18 ≤ 2^d := by
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) w
    rw [Nat.pow_add] at v
    have b : 0 < 2^m := Nat.pow_pos (by decide)
    omega
  delta rounds Parity.depth
  exact fit (2^17) (2^18) (by decide)
end
end Exchanges

/- ExchangeConnection -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Port Point natKey realize left pull)
open Caucus (group mark)
attribute [local irreducible] rounds lenses checks Parity.depth Caucus.rounds Tickets.height

def view (x : Office) := pull left (showAt front x)

def linked (g : Locks.Gate) (p : Point) :=
  Caucus.equal (pull left p) ∧ Caucus.affirm g (pull left p)

theorem circuit {g} (v : Spectrum.binary g) : Parity.pool Parity.depth (linked g) := by
  have p := Parity.ballot ((Caucus.matching v).later
    (Nat.le_trans (Nat.le_add_right _ 4) Caucus.room)) left Parity.lChart
  have t := Parity.ballot (Caucus.sameNumber.later (Nat.zero_le Caucus.rounds)) left Parity.lChart
  exact (t.times p).raise (Nat.le_trans (Nat.le_succ _) Parity.room)

theorem frontSlot {x : Office} {i} (h : x.slot 0 = address i) : view x none = mark i := by
  change realize (send (x.slot 0)) = _
  rw [h,parcelKey]
  rfl

theorem rearSlot {x : Office} {j} (a : ∀ i, (showAt rear x).1 i = natKey j) :
    ∀ b, view x (group b) = mark j := by
  intro b
  have u (i) : realize ((showAt rear x).1 i) = mark j := by rw [a];rfl
  rcases b with ⟨(_|_),(_|_)⟩
  · exact u 0
  · exact u 1
  · exact u 2
  exact u 3

theorem zeroAt {p : Point} (i : Nat) : (locate rear (start i) p).slot 0 = address i := by
  have e : ¬∃ j, rear j = 0 := by
    rintro ⟨j,h⟩
    exact Nat.succ_ne_zero _ (congrArg (fun k : Slot => k.val) h)
  simp [locate,e,start]

def opening := routes rear (List.finRange 17) true

theorem fixedZero {x y} (a : away opening x y) : x.slot 0 = y.slot 0 := by
  apply a.1
  intro w
  rcases List.mem_append.mp w with c|c
  · obtain ⟨j,_,e⟩ := List.mem_map.mp c
    exact Nat.succ_ne_zero _ (congrArg (fun k : Slot => k.val) (Option.some.inj e))
  simp at c

theorem sameRear {y : Office} {j} (a : ∀ b, view y (group b) = mark j)
    (d : ∀ k, y.slot (rear k) = y.slot (rear 0)) :
    (showAt rear y).1 = fun _ => natKey j := by
  funext i
  change send (y.slot (rear i)) = _
  rw [d]
  exact Parity.unique (a Tickets.Axis.north)

theorem getSlot {x : Office} {j} (a : ∀ k, (showAt rear x).1 k = natKey j) (k) :
    x.slot (rear k) = address j := by
  simpa [showAt] using congrArg post (a k)
end
end Exchanges

/- ExchangeTransfer -/
namespace Exchanges
open Classical
noncomputable section
open Parity (Point natKey bank width pool trace)
attribute [local irreducible] rounds lenses checks Parity.depth Caucus.rounds width

theorem transfer {i j u} {g : Locks.Gate} {p : Parity.Tensor}
    (v : Spectrum.binary g) (r : pool Parity.depth p) (h : trace p j = true)
    (w : g i j) (e : hue rounds (start i) = hue rounds (start u)) :
    ∃ k, trace p k = true ∧ g u k := by
  rw [trace,decide_eq_true_eq] at h
  obtain ⟨z,t⟩ := h
  let q : Point := (fun _ => natKey j,z)
  let x := locate rear (start i) q
  have a : away opening (start i) x := permitted (by
    refine ⟨?_,by simp⟩
    intro i b
    exact False.elim (b (List.mem_finRange _)))
  have b : opening.length ≤ 18 := lengthRoutes _ _ _
  obtain ⟨y,d,m⟩ := follow (n:=18*Parity.depth) opening
    (earlier e (Nat.le_trans (Nat.add_le_add_left b _) allowance)) a
  have xq : showAt rear x = q := located rearOk _ _
  have eq (k) : (showAt rear x).1 k = natKey j := by rw [xq]
  have f := rearSlot eq
  have linkedX : linked g (showAt front x) :=
    ⟨⟨j,f⟩,(Caucus.result (frontSlot (x:=x) (zeroAt i)) f).mpr w⟩
  obtain ⟨⟨k,hk⟩,bq⟩ := (translation (circuit v) front frontOk x y m).mp linkedX
  refine ⟨k,?_,(Caucus.result (frontSlot (x:=y) (i:=u) (fixedZero d).symm) hk).mp bq⟩
  have g (l) := (agrees m (rear l) (rear 0)).mp ((getSlot eq l).trans (getSlot eq 0).symm)
  have zt := (translation r rear rearOk x y m).mp (by rw [xq];exact t)
  have one := sameRear hk g
  rw [trace,decide_eq_true_eq]
  refine ⟨(showAt rear y).2,?_⟩
  rw [← one]
  exact zt

theorem identified {H : Nat → Nat} (a : Spectrum.binary (fun i j => i ≤ H j))
    {x : Parity.Row} (f : bank x) {n j} (b : Parity.short n x) (t : x j = true) :
    ∀ i, i ≤ H j → eligible i := by
  obtain ⟨p,u,rfl⟩ := f
  obtain ⟨m,v⟩ := Parity.ceil H (List.range n)
  intro i w
  refine ⟨m,?_⟩
  intro k e
  obtain ⟨l,c,z⟩ := transfer a u t w e.symm
  have h : l < n := Nat.lt_of_not_ge fun h => Bool.noConfusion (c.symm.trans (b l h))
  exact Nat.lt_of_le_of_lt z (v l (List.mem_range.mpr h))

theorem among {H : Nat → Nat} (a : Spectrum.binary (fun i j => i ≤ H (2^(j+1))))
    (h : 0 < width bank) :
    ∀ i, i ≤ H (2^width bank) → eligible i := by
  obtain ⟨b,w⟩ := Parity.attained Parity.cutoff
  generalize width bank = m at *
  cases m with
  | zero => contradiction
  | succ k =>
    obtain ⟨x,u,t,z⟩ := Parity.lastBit b (fun h => Nat.not_succ_le_self k (w _ h))
    exact identified a u t z
end
end Exchanges

/- ApogeeScale -/
namespace Apogee
open Classical
noncomputable section
open Orbit (Climb beyond)

def variations : Nat → Climb
  | 0 => Substitution.cross
  | n+1 => beyond (variations n)

def part (n : Nat) :=
  variations n Strata.ring Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def tune (p : Nat → Nat) (x : Nat) := part (p x) p x

def height (p : Nat → Nat) (x : Nat) := p (tune (Orbit.height p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p (2^(j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ i ≤ limit (2^(j+1)) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Apogee

/- HarmonicsApogee -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.ap_variations {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))))) e (fun _ _ => @Apogee.variations) 2360 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h7 := Form.num.map (h5.map h5)
    let h8 := e.with h7
    let h9 := h7.here e
    let h15 := h9.under Form.num
    let h16 := Form.num.here h8
    let h23 := Form.num.every ((h15.ap (h16.succ)).test ((Gate.or_beyond (h8.with Form.num)).ap (h15.ap h16)))
    refine h7.solve (((h9.ap (Gate.nat 0 h8)).test (Gate.su_cross h8)).and h23) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Apogee.variations.eq_2,b,← h]
    rintro rfl
    exact ⟨Apogee.variations.eq_1,Apogee.variations.eq_2⟩
  decide

theorem Gate.ap_part {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Apogee.part) 2500 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h7 := Gate.sp_chorus h1
    let h10 := h7.ap (Gate.cad_sweep h1)
    let h12 := Gate.cad_flight h1
    let h13 := (((((Gate.ap_variations h1).ap (Form.num.here e)).ap (Gate.st_ring h1)).ap h7).ap h10).ap h12
    let h14 := Form.num.map Form.num
    exact (Form.num.abstract (h14.map h14) h13)
  decide

theorem Gate.ap_tune {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Apogee.tune) 2645 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h7 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.ap_part (h2.with Form.num)).ap (h6.ap h7)).ap h6).ap h7)
    exact (h1.abstract h1 h12)
  decide

theorem Gate.ap_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Apogee.height) 2790 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.ap_tune h3).ap ((Gate.or_height h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.ap_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Apogee.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h23 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h25 := ((Gate.ap_height h4).ap h6).ap (((Gate.l_pow h4).ap (Gate.nat 2 h4)).ap h23)
    let h26 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h25
    let h30 := Form.num.map Form.truth
    exact (Form.num.abstract h30 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h26))))
  decide
end
end Harmonics

/- ApogeeGrowth -/
namespace Apogee
open Classical
noncomputable section
open Strata Chime TreeColors Spectrum

theorem authorized : Spectrum.binary (fun i j => i ≤ limit (2^(j+1))) :=
  fromBox condition (Harmonics.Gate.ap_condition Harmonics.desk Harmonics.Form.num) _ answers

theorem each (n : Nat) : Orbit.expands (variations n) := by
  induction n with
  | zero => exact Orbit.root
  | succ _ g => exact g.next

theorem stage (n : Nat) : rising (part n) :=
  ((((each n).again Substitution.ground).again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem transport (n : Nat) : lifts (part n) :=
  ((((each n).again Substitution.ground).again Strata.base).again diagonal.more).carry Cadence.takesOff Cadence.carries
variable {p : Rate} {x n m : Nat}

theorem leap (n) (t : fast p) (h : 256 ≤ x) : 2*part n p x < part (n+1) p x :=
  (each n).higher Substitution.ground Strata.base diagonal.more Cadence.takesOff t h (n:=1) (by have := t x h;omega)

theorem ordered (t : fast p) (h : 256 ≤ x) (a : n ≤ m) : part n p x ≤ part m p x := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih <| Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_of_lt (leap k t h))

theorem swift : rising tune := fun p t x h => stage (p x) p t x h

theorem lift : lifts tune := fun p q s t a x y h b =>
  Nat.le_trans (transport _ p q s t a x y h b) (ordered t (Nat.le_trans h b) (a x y h b))

theorem measure : Spectrum.pays (tune (ArrowRows.step (Summit.count Summit.rank101))) limit :=
  Orbit.measure.raise lift swift
end
end Apogee

/- ApogeeVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false
attribute [local irreducible] Exchanges.rounds Exchanges.checks Parity.depth Parity.width
  hundredFirstEntry hundredSecondEntry

theorem hundredSecondUpper {r} (g : Exchanges.legal r) (l : List Nat) :
    Exchanges.wires r l ≤ l.length*l.length/4 :=
  Exchanges.mantel g l

theorem hundredSecondSplit (l : List Nat) (h : l.Nodup) :
    ∃ r, Exchanges.legal r ∧ Exchanges.wires r l = l.length/2 * (l.length-l.length/2) := by
  rw [← Exchanges.middle]
  exact Exchanges.split l h

theorem hundredSecondFinite :
    ∃ l : List Nat, l.Nodup ∧ ∀ i, i ∈ l ↔ Exchanges.eligible i := Exchanges.listAll

theorem hundredSecondAttained :
    Exchanges.attainable Exchanges.eligible hundredSecondEntry ∧
    ∀ n, Exchanges.attainable Exchanges.eligible n → n ≤ hundredSecondEntry := by
  unfold hundredSecondEntry
  exact Exchanges.best

theorem hundredSecondExact {l : List Nat} (u : l.Nodup) (v : ∀ i, i ∈ l ↔ Exchanges.eligible i) :
    hundredSecondEntry = l.length*l.length/4 := by
  unfold hundredSecondEntry Exchanges.total
  exact Exchanges.optimal u v

theorem hundredSecondTranslation {n p} (a : Parity.pool n p) :
    Exchanges.valid (18*n) p := Exchanges.translation a

theorem hundredSecondRounds : 18 * Parity.depth + 18 ≤ Exchanges.rounds := Exchanges.allowance

theorem hundredSecondEligible : ∀ i, i ≤ Apogee.limit hundredFirstEntry → Exchanges.eligible i := by
  have pos (a m : Nat) (v : 256 ≤ a) (e : a = 2^m) : 0 < m := by
    cases m with
    | zero => rw [e] at v; contradiction
    | succ k => exact Nat.zero_lt_succ k
  have b := pos _ _ hundredFirstLarge hundredFirstCount
  rw [hundredFirstCount]
  exact Exchanges.among Apogee.authorized b
namespace Summit

def rank102 := Apogee.tune (step (count rank101))

theorem cables102 {x} (w : fits x hundredFirstEntry) :
    Exchanges.quarter (2^(step (count rank102) x)+2) ≤ hundredSecondEntry := by
  unfold hundredSecondEntry
  apply Exchanges.certified
  intro i b
  exact hundredSecondEligible i (Nat.le_trans (Nat.le_of_lt_succ b) (Apogee.measure w))

theorem cutRise (m : Nat) : m < Exchanges.quarter (m+2) := by
  unfold Exchanges.quarter
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [show (m+2)*(m+2) = (m+1)*4+m*m by grind]
  exact Nat.le_add_right _ _

theorem measured102 {x} (w : fits x hundredFirstEntry) :
    2^(step (count rank102) x) < hundredSecondEntry :=
  Nat.lt_of_lt_of_le (cutRise _) (cables102 w)

theorem transfer102 {x} (w : fits x hundredFirstEntry) :
    fits (step (count rank102) x) hundredSecondEntry ∧
    step (count rank102) x < hundredSecondEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured102 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank102 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem hundredSecondJump :
    repeatOp unit (Summit.count Summit.rank102 hundredFirstEntry) hundredFirstEntry < hundredSecondEntry :=
  (Summit.transfer102 ⟨hundredFirstLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredSecondWins : hundredFirstEntry < hundredSecondEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredFirstLarge))
    (Fresh.single hundredFirstLarge PlotScale.hundredSecondJump)

theorem hundredSecondLarge : 256 ≤ hundredSecondEntry :=
  Nat.le_trans hundredFirstLarge (Nat.le_of_lt hundredSecondWins)
end
end TreeColors

/- GalleryRuns -/
namespace Galleries
open Classical
noncomputable section

abbrev Cell := Nat × Nat

abbrev Board := Cell → Prop

abbrev Score := Nat → Nat

def lower (B : Board) :=
  ∀ {a b i j : Nat}, B (i,j) → a ≤ i → b ≤ j → B (a,b)

def bounded (B : Board) := ∃ t, ∀ c, B c → c.1 < t ∧ c.2 < t

def diagram (B : Board) := lower B ∧ bounded B

inductive path (f : Score) (r : Nat → Nat → Prop) : Nat → Nat → Prop
  | start (i) : path f r i 0
  | step {i j k} : path f r i k → i < j → r (f i) (f j) → path f r j (k+1)

def rising (f : Score) := path f (fun x y => x < y)

def falling (f : Score) := path f (fun x y => y < x)

def play (B : Board) (f : Score) (n : Nat) :=
  (∀ i j, i < j → j < n → f i ≠ f j) ∧
  ∀ i, i < n → ∀ a b, rising f i a → falling f i b → B (a,b)

def lists (B : Board) (l : List Cell) :=
  l.Nodup ∧ ∀ c, c ∈ l ↔ B c

def attained (B : Board) (n : Nat) :=
  (∃ f, play B f n) ∧ ∀ f m, play B f m → m ≤ n
end
end Galleries

/- GalleryAlgebra -/
namespace Galleries
open Classical
noncomputable section
universe u

abbrev Plot (X : Type u) := X → X → Prop

abbrev Art (X : Type u) := Plot X → Prop
variable {X : Type u}

def turn (p : Plot X) : Plot X := fun x y => p y x

def meet (p q : Plot X) : Plot X := fun x y => p x y ∧ q x y

def negative (p : Plot X) : Plot X := fun x y => ¬p x y

def join (p q : Plot X) : Plot X := fun x y => ∃ z, p x z ∧ q z y

inductive mask (A : Art X) : Art X where
  | full : mask A (fun _ _ => True)
  | base {p} : A p → mask A p
  | flip {p} : mask A p → mask A (turn p)
  | stack {p q} : mask A p → mask A q → mask A (meet p q)
  | invert {p} : mask A p → mask A (negative p)

def links (A : Art X) : Art X := fun r =>
  A r ∨ ∃ p q, A p ∧ A q ∧ r = join p q

def art (L : List (Plot X)) : Nat → Art X
  | 0 => mask (fun p => p ∈ L)
  | k+1 => mask (links (art L k))

def face (f : X → Prop) : Plot X := fun x _ => f x

def project (h : Nat → X) (p : Plot X) : Board := fun c => p (h c.1) (h c.2)

def possible (L : List (Plot X)) (h : Nat → X) (k n : Nat) :=
  ∃ r f, art L k r ∧ diagram (project h r) ∧ play (project h r) f n

def record (L : List (Plot X)) (h : Nat → X) (k : Nat) :=
  if a : ∃ n, possible L h k n ∧ ∀ m, possible L h k m → m ≤ n
  then choose a else 0
end
end Galleries

/- GallerySurface -/
namespace Galleries
open Classical
noncomputable section

abbrev Tint.{u} := (A : Type u) × A

inductive Tile where
  | pixel (data : Tint.{4}) (tone : Nat)
  | lay (front back : Tile)

structure Filter.{u} where
  source : Type u
  target : Type u
  ground : Type u
  apply : source → target
  tone : source
  trail : List source

abbrev Duo.{u} (A : Type u) := Bool → A

structure Palette where
  images : Duo Tile
  light : Duo Nat
  matte : Duo Filter.{0}
  silk : Duo Filter.{1}
  satin : Duo Filter.{2}
  gloss : Duo Filter.{3}

abbrev Space := Fin 25

abbrev Image := (Space → Tile) × Palette

def sample.{u} {A : Type u} (x : A) : Tint.{u} := ⟨_,x⟩

def black (z : Tint.{0}) : Tile := .pixel (sample (ULift.up.{4} z)) 0

def red (z : Tint.{1}) : Tile := .pixel (sample (ULift.up.{4} z)) 1

def green (z : Tint.{2}) : Tile := .pixel (sample (ULift.up.{4} z)) 2

def blue (z : Tint.{3}) : Tile := .pixel (sample (ULift.up.{4} z)) 3

def white (z : Tint.{4}) : Tile := .pixel z 4

def grey (n : Nat) := black (sample n)

def neutral.{u} : Filter.{u} := ⟨ULift.{u} Nat,ULift.{u} Nat,ULift.{u} Nat,id,ULift.up 0,[]⟩

def clear : Palette := ⟨fun _ => grey 0,fun _ => 0,fun _ => neutral,
  fun _ => neutral,fun _ => neutral,fun _ => neutral⟩

def solid (n : Nat) : Image := (fun _ => grey n, clear)
end
end Galleries

/- GalleryPigments -/
namespace Galleries
open Classical
noncomputable section

abbrev Swatch := Palette → Tile

abbrev Tool.{u} (A : Type u) := A → A → Tile

def options.{u} {A : Type u} (f : Palette → Duo A) (tools : List (Tool A)) : List Swatch :=
  tools.flatMap fun g => [false,true].flatMap fun i =>
    [false,true].map fun j p => g (f p i) (f p j)

def standards : List Tile :=
  [black (sample false),black (sample true),black (sample ()),
   black (sample False),black (sample True),red (sample Nat),red (sample Int),
   red (sample Bool),red (sample Unit),red (sample Prop),green (sample Type),
   blue (sample (Type 1)),white (sample (Type 2)),green (sample Tint.{0}),
   blue (sample Tint.{1}),white (sample Tint.{2})]

def blend : List (Nat → Nat → Nat) :=
  [(· + ·),(· - ·),(· * ·),(· / ·),(· % ·),(· ^ ·),min,max,
   fun x _ => x,fun _ _ => 0,fun _ _ => 1,
   fun x _ => x+1, fun x y => x+y+1,fun x y => x*y+1]

def primary : List Swatch :=
  standards.map (fun a _ => a) ++
  options Palette.images [fun a _ => a,Tile.lay] ++
  options Palette.light (blend.map (fun f a b => grey (f a b)))

abbrev Mix.{u,v} (A : Type u) (B : Type v) := A → A → B

def tones.{u} : List (Mix Filter.{u} Tint.{u}) :=
  [fun x _ => sample x.tone,
   fun x _ => sample x.apply,
   fun x _ => sample (x.apply x.tone),
   fun x _ => sample x.trail,
   fun x _ => sample (x.tone::x.trail),
   fun x _ => sample ([] : List x.ground),
   fun x _ => sample (fun _ : x.source => x.tone),
   fun x _ => sample (x.tone,x.trail),
   fun x _ => sample (x.tone,x.apply x.tone),
   fun x y => sample (x.tone,y.tone),
   fun x y => sample (x.apply x.tone,y.tone),
   fun x y => sample (x.apply x.tone,y.apply y.tone)]

def media.{u} : List (Mix Filter.{u} (Type u)) :=
  [fun x _ => x.source,fun x _ => x.target,fun x _ => x.ground,
   fun x _ => List x.source,fun x _ => List x.ground,
   fun x _ => x.source × x.ground,fun x _ => x.ground → x.source,
   fun x y => x.ground × y.ground,fun x y => x.ground → y.ground,
   fun x y => x.source → y.target]

def dyes.{u} (a : Tint.{u} → Tile) (b : Tint.{u+1} → Tile) : List (Tool Filter.{u}) :=
  (tones.map fun f x y => a (f x y)) ++
  (tones.map fun f x y => b (sample (f x y))) ++
  (media.map fun f x y => b (sample (f x y)))

def glazing.{u,v} (a : Tint.{max u v} → Tile) (b : Tint.{max u v+1} → Tile) : List (Tool Filter.{u}) :=
  (tones.map fun f x y => a (sample (ULift.up.{v} (f x y).2))) ++
  (media.map fun f x y => b (sample (ULift.{v} (f x y))))
end
end Galleries

/- GalleryMasks -/
namespace Galleries
open Classical
noncomputable section

def swatches : List Swatch :=
  primary ++
  options Palette.matte (dyes black red) ++
  options Palette.silk (dyes red green) ++
  options Palette.satin (dyes green blue) ++
  options Palette.gloss (dyes blue white) ++
  options Palette.matte (glazing.{0,0} black red) ++
  options Palette.matte (glazing.{0,1} red green) ++
  options Palette.silk (glazing.{1,1} red green) ++
  options Palette.matte (glazing.{0,2} green blue) ++
  options Palette.silk (glazing.{1,2} green blue) ++
  options Palette.satin (glazing.{2,2} green blue) ++
  options Palette.matte (glazing.{0,3} blue white) ++
  options Palette.silk (glazing.{1,3} blue white) ++
  options Palette.satin (glazing.{2,3} blue white) ++
  options Palette.gloss (glazing.{3,3} blue white)

def pixel (i j : Space) : Plot Image := fun x y => x.1 i = y.1 j

def merge (i j k : Space) : Plot Image := fun x y => x.1 i = Tile.lay (y.1 j) (y.1 k)

def matchAt (i : Space) (f : Swatch) : Plot Image := fun x y => x.1 i = f y.2

def same : Plot Image := fun x y => x.2 = y.2

def cells := List.finRange 25

def calibrate : Plot Image := fun x y => y = solid (x.2.light false)

def backgrounds := calibrate :: same :: cells.flatMap fun i =>
  (cells.map (pixel i)) ++
  (cells.flatMap fun j => cells.map (merge i j)) ++
  swatches.map (matchAt i)

def arrangements : Nat → Nat
  | 0 => 1
  | n+1 => arrangements n * (n+1)

/-- One layer per ordering of all monochrome five-by-five rasters. -/
def depth := arrangements (2^25)

def score := record backgrounds solid depth
end
end Galleries

/- ColorGallery -/
namespace TreeColors

noncomputable def hundredThirdEntry := Galleries.score
end TreeColors

/- GalleryRanks -/
namespace Galleries
open Classical
noncomputable section
variable {f : Score} {r : Nat → Nat → Prop} {i j k n : Nat} {B : Board}

theorem path.bound (h : path f r i k) : k ≤ i := by
  induction h with
  | start _ => exact Nat.zero_le _
  | step _ e _ u => exact Nat.lt_of_le_of_lt u e

theorem peak {P : Nat → Prop} (a : P 0) (b : ∀ k, P k → k ≤ n) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  induction n with
  | zero => exact ⟨_,a,b⟩
  | succ n ih =>
    by_cases e : P (n+1)
    · exact ⟨_,e,b⟩
    exact ih fun k p => Nat.le_of_lt_succ <| Nat.lt_of_le_of_ne (b k p) (fun v => e (Eq.mp (congrArg P v) p))

theorem longest (f : Score) (r : Nat → Nat → Prop) (i : Nat) :
    ∃ k, path f r i k ∧ ∀ m, path f r i m → m ≤ k :=
  peak (.start i) (n:=i) fun _ h => h.bound

def height (f : Score) (r : Nat → Nat → Prop) (i : Nat) :=
  choose (longest f r i)

def place (f : Score) (i : Nat) : Cell :=
  (height f (fun x y => x < y) i, height f (fun x y => y < x) i)

theorem higher (b : i < j) (a : r (f i) (f j)) : height f r i < height f r j :=
  (choose_spec (longest f r j)).2 _ (.step (choose_spec (longest f r i)).1 b a)

theorem different (b : i < j) (a : f i ≠ f j) : place f i ≠ place f j := by
  intro e
  rcases Nat.lt_or_gt_of_ne a with u|v
  · exact Nat.ne_of_lt (higher (r:=fun x y => x < y) b u) (congrArg Prod.fst e)
  exact Nat.ne_of_lt (higher (r:=fun x y => y < x) b v) (congrArg Prod.snd e)

theorem seats (p : play B f n) : ∃ l : List Cell, l.Nodup ∧ (∀ c ∈ l, B c) ∧ l.length = n := by
  refine ⟨(List.range n).map (place f),?_,?_,by simp⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j u v h
    have w : j < n := by simpa using v
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
    exact different h (p.1 _ _ h w)
  intro c e
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp e
  exact p.2 i (List.mem_range.mp a) _ _ (choose_spec (longest _ _ _)).1 (choose_spec (longest _ _ _)).1

theorem upper {l} (s : lists B l) (p : play B f n) : n ≤ l.length := by
  obtain ⟨a,u,b,e⟩ := seats p
  exact e ▸ u.length_le_of_subset fun {c} h => (s.2 c).mpr (b c h)
end
end Galleries

/- GalleryGrid -/
namespace Galleries
open Classical
noncomputable section

def before (a b : Cell) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def strip (t i : Nat) : List Cell := (List.range t).map (fun j => (i,j))

def grid (t : Nat) := (List.range t).flatMap (strip t)

theorem inStrip {t i : Nat} {c : Cell} : c ∈ strip t i ↔ c.1 = i ∧ c.2 < t := by
  rcases c with ⟨a,b⟩
  simp [strip,eq_comm,and_comm]
  grind

theorem inGrid {t : Nat} {c : Cell} : c ∈ grid t ↔ c.1 < t ∧ c.2 < t := by
  simp [grid,inStrip]
  grind

theorem gridArea (t) : (grid t).length = t*t := by
  have size (l : List Nat) : (l.flatMap (strip t)).length = l.length*t := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [strip]
  rw [grid,size,List.length_range]

theorem ordered (t : Nat) : (grid t).Pairwise before := by
  have seq (l : List Nat) (p : l.Pairwise (fun x y => x < y)) :
      (l.flatMap (strip t)).Pairwise before := by
    induction l with
    | nil => exact .nil
    | cons i l ih =>
      rw [List.flatMap_cons,List.pairwise_append]
      obtain ⟨a,b⟩ := List.pairwise_cons.mp p
      refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => Or.inr ⟨rfl,h⟩)),ih b,?_⟩
      intro x u y v
      obtain ⟨k,h,w⟩ := List.mem_flatMap.mp v
      left
      rw [(inStrip.mp u).1,(inStrip.mp w).1]
      exact a _ h
  exact seq _ List.pairwise_lt_range

theorem noCopies {l : List Cell} (a : l.Pairwise before) : l.Nodup := by
  apply a.imp
  rintro x y b rfl
  unfold before at b
  omega

def layout (B : Board) (t : Nat) := (grid t).filter (fun c => decide (B c))

theorem seated {B : Board} {t} (h : ∀ c, B c → c.1 < t ∧ c.2 < t) : lists B (layout B t) := by
  refine ⟨(noCopies (ordered t)).filter _,?_⟩
  intro c
  rw [layout,List.mem_filter,inGrid,decide_eq_true_eq]
  exact ⟨And.right,fun a => ⟨h c a,a⟩⟩
end
end Galleries

/- GalleryParade -/
namespace Galleries
open Classical
noncomputable section

def readAt (l : List Cell) (i : Nat) : Cell :=
  if h : i < l.length then l[i] else (0,0)

def grade (t : Nat) (a : Cell) := t*a.1 + (t-1-a.2)

def parade (t : Nat) (l : List Cell) : Score := fun i => grade t (readAt l i)
variable {l : List Cell} {i j k n t : Nat} {B : Board}

theorem inside (u : i < l.length) : readAt l i ∈ l := by
  rw [readAt,dite_eq_left u]
  exact List.getElem_mem _

theorem block {a b : Cell} (u : a.1 < b.1) (x : a.2 < t) : grade t a < grade t b := by
  have w := Nat.mul_le_mul_left t u
  rw [Nat.mul_succ] at w
  unfold grade
  omega

theorem sorted (p : l.Pairwise before) (w : ∀ c ∈ l, c.2 < t)
    (h : i < j) (u : j < l.length) :
    ((readAt l i).1 < (readAt l j).1 ∧ parade t l i < parade t l j) ∨
    ((readAt l i).2 < (readAt l j).2 ∧ parade t l j < parade t l i) := by
  have v := Nat.lt_trans h u
  have x := w _ (inside v)
  have b : before (readAt l i) (readAt l j) := by
    rw [readAt,dite_eq_left v,readAt,dite_eq_left u]
    exact List.pairwise_iff_getElem.mp p _ _ v u h
  rcases b with b|⟨e,a⟩
  · exact Or.inl ⟨b,block b x⟩
  have y := w _ (inside u)
  right
  refine ⟨a,?_⟩
  unfold parade grade
  rw [e]
  omega

theorem lengthBy {f : Score} {g : Nat → Nat} {r : Nat → Nat → Prop}
    (u : ∀ i j, i < j → j < n → r (f i) (f j) → g i < g j)
    (h : path f r i k) (v : i < n) : k ≤ g i := by
  induction h with
  | start => exact Nat.zero_le _
  | step _ e a ih => exact Nat.lt_of_le_of_lt (ih (Nat.lt_trans e v)) (u _ _ e v a)

theorem deal (p : l.Pairwise before) (w : ∀ c ∈ l, c.2 < t)
    (d : lower B) (m : ∀ c ∈ l, B c) : play B (parade t l) l.length := by
  constructor
  · intro i j h u
    rcases sorted p w h u with ⟨_,e⟩|⟨_,e⟩
    · exact Nat.ne_of_lt e
    exact Nat.ne_of_gt e
  intro i v a b g f
  have left : a ≤ (readAt l i).1 := by
    apply lengthBy (g:=fun j => (readAt l j).1) _ g v
    intro j k u y z
    rcases sorted p w u y with ⟨e,_⟩|⟨_,e⟩
    · exact e
    exact False.elim (Nat.lt_asymm e z)
  have right : b ≤ (readAt l i).2 := by
    apply lengthBy (g:=fun j => (readAt l j).2) _ f v
    intro j k u y z
    rcases sorted p w u y with ⟨_,e⟩|⟨e,_⟩
    · exact False.elim (Nat.lt_asymm e z)
    exact e
  exact d (m _ (inside v)) left right

theorem area {l : List Cell} (a : diagram B) (s : lists B l) : attained B l.length := by
  refine ⟨?_,fun _ _ p => upper s p⟩
  obtain ⟨t,h⟩ := a.2
  have e := seated h
  have eq : l.length = (layout B t).length := Nat.le_antisymm
    (s.1.length_le_of_subset fun {c} b => (e.2 c).mpr ((s.2 c).mp b))
    (e.1.length_le_of_subset fun {c} b => (s.2 c).mpr ((e.2 c).mp b))
  rw [eq]
  exact ⟨_,deal ((ordered t).filter _) (fun c b => (h c ((e.2 c).mp b)).2)
    a.1 (fun c b => (e.2 c).mp b)⟩
end
end Galleries

/- GalleryChoices -/
namespace Galleries
open Classical
noncomputable section
universe u
variable {X : Type u}

def small {Y : Type u} (P : Y → Prop) := ∃ l : List Y, ∀ y, P y → y ∈ l

def agrees (l : List (Plot X)) (a b c d : X) :=
  ∀ r ∈ l, r a b ↔ r c d

def determined (l : List (Plot X)) (p : Plot X) :=
  ∀ a b c d, agrees l a b c d → (p a b ↔ p c d)

def select (p q r : Plot X) : Plot X := fun x y => if p x y then q x y else r x y

def choices : List (Plot X) → List (Plot X)
  | [] => [(fun _ _ => False),(fun _ _ => True)]
  | p::l => (choices l).flatMap fun q => (choices l).map (select p q)

def branch (l : List (Plot X)) (p r : Plot X) : Plot X :=
  fun a b => ∃ x y, agrees l a b x y ∧ p x y ∧ r x y
variable {l : List (Plot X)} {p : Plot X}

theorem branchTest (l : List (Plot X)) (p r : Plot X) : determined l (branch l p r) := by
  intro a b c d h
  constructor
  · rintro ⟨x,y,w,u,v⟩
    exact ⟨x,y,fun f t => (h f t).symm.trans (w f t),u,v⟩
  rintro ⟨x,y,w,u,v⟩
  exact ⟨x,y,fun f t => (h f t).trans (w f t),u,v⟩

theorem chooseTree (h : determined l p) : p ∈ choices l := by
  induction l generalizing p with
  | nil =>
    by_cases e : ∃ a b, p a b
    · obtain ⟨x,y,w⟩ := e
      have z : p = (fun _ _ => True) := by
        funext a b
        exact propext <| iff_true_intro ((h x y a b (by simp [agrees])).mp w)
      rw [z]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have z : p = (fun _ _ => False) := by
      funext a b
      exact propext <| iff_false_intro (fun w => e ⟨a,b,w⟩)
    rw [z]
    exact List.mem_cons_self
  | cons r l ih =>
    rw [choices]
    refine List.mem_flatMap.mpr ⟨_,ih (branchTest l r p),List.mem_map.mpr
      ⟨_,ih (branchTest l (negative r) p),?_⟩⟩
    funext a b
    apply propext
    rw [select]
    by_cases u : r a b
    · rw [ite_eq_left u]
      constructor
      · rintro ⟨x,y,w,v,g⟩
        apply (h a b x y ?_).mpr g
        intro f e
        rcases List.mem_cons.mp e with rfl|b
        · exact iff_of_true u v
        exact w _ b
      exact fun g => ⟨a,b,fun _ _ => Iff.rfl,u,g⟩
    rw [ite_eq_right u]
    constructor
    · rintro ⟨x,y,w,v,g⟩
      apply (h a b x y ?_).mpr g
      intro f e
      rcases List.mem_cons.mp e with rfl|b
      · exact iff_of_false u v
      exact w _ b
    exact fun g => ⟨a,b,fun _ _ => Iff.rfl,u,g⟩
end
end Galleries

/- GalleryFinite -/
namespace Galleries
open Classical
noncomputable section
universe u
variable {X : Type u} {A : Art X} {p : Plot X}

def reflects (l : List (Plot X)) := l ++ l.map turn

theorem reverse {l : List (Plot X)} {a b c d}
    (e : agrees (reflects l) a b c d) : agrees (reflects l) b a d c := by
  intro f t
  rcases List.mem_append.mp t with s|s
  · exact e (turn f) <| List.mem_append_right _ (List.mem_map.mpr ⟨_,s,rfl⟩)
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp s
  exact e g (List.mem_append_left _ h)

theorem mask.smallOf (u : small A) : small (mask A) := by
  obtain ⟨l,h⟩ := u
  refine ⟨choices (reflects l),?_⟩
  intro f a
  apply chooseTree
  induction a with
  | full => exact fun _ _ _ _ _ => Iff.rfl
  | base b => exact fun _ _ _ _ e => e _ <| List.mem_append_left _ (h _ b)
  | flip _ i => exact fun _ _ _ _ e => i _ _ _ _ (reverse e)
  | stack _ _ i j => exact fun _ _ _ _ e => and_congr (i _ _ _ _ e) (j _ _ _ _ e)
  | invert _ i => exact fun _ _ _ _ e => not_congr (i _ _ _ _ e)

theorem linkBound (u : small A) : small (links A) := by
  obtain ⟨l,h⟩ := u
  refine ⟨l ++ l.flatMap (fun p => l.map (join p)),?_⟩
  rintro r (a|⟨p,q,v,b,rfl⟩)
  · exact List.mem_append_left _ (h _ a)
  exact List.mem_append_right _ <| List.mem_flatMap.mpr
    ⟨p,h _ v,List.mem_map.mpr ⟨_,h _ b,rfl⟩⟩

theorem finite (l : List (Plot X)) (k : Nat) : small (art l k) := by
  induction k with
  | zero => exact mask.smallOf ⟨l,fun _ u => u⟩
  | succ _ h => exact mask.smallOf (linkBound h)
end
end Galleries

/- GalleryBest -/
namespace Galleries
open Classical
noncomputable section
universe u
variable {X : Type u} {L : List (Plot X)} {k n : Nat} {h : Nat → X} {p : Plot X}

theorem maskAt (L : List (Plot X)) (k : Nat) :
    ∃ A, art L k = mask A := by
  cases k with
  | zero => exact ⟨_,rfl⟩
  | succ _ => exact ⟨_,rfl⟩

theorem blank (L : List (Plot X)) (k : Nat) : art L k (fun _ _ => False) := by
  obtain ⟨A,e⟩ := maskAt L k
  rw [e,show (fun _ _ : X => False) = negative (fun _ _ => True) by funext a b;simp [negative]]
  exact .invert .full

theorem vacant (L : List (Plot X)) (h : Nat → X) (k : Nat) : possible L h k 0 :=
  ⟨_,fun _ => 0,blank L k,⟨fun e => False.elim e,0,fun _ e => False.elim e⟩,
    (fun _ _ _ b => False.elim (Nat.not_lt_zero _ b)),fun _ b => False.elim (Nat.not_lt_zero _ b)⟩

theorem common (l : List (Plot X)) (h : Nat → X) :
    ∃ b, ∀ p ∈ l, diagram (project h p) → ∀ f n, play (project h p) f n → n ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons r l ih =>
    obtain ⟨b,t⟩ := ih
    by_cases a : diagram (project h r)
    · obtain ⟨m,v⟩ := a.2
      refine ⟨b+(layout (project h r) m).length,?_⟩
      intro p u e f n z
      rcases List.mem_cons.mp u with rfl|g
      · exact Nat.le_trans (upper (seated v) z) (Nat.le_add_left _ _)
      exact Nat.le_trans (t _ g e _ _ z) (Nat.le_add_right _ _)
    refine ⟨b,?_⟩
    intro p u e
    rcases List.mem_cons.mp u with rfl|g
    · contradiction
    exact t _ g e

theorem optimum (L : List (Plot X)) (h : Nat → X) (k) :
    possible L h k (record L h k) ∧ ∀ m, possible L h k m → m ≤ record L h k := by
  obtain ⟨l,u⟩ := finite L k
  obtain ⟨b,v⟩ := common l h
  have w : ∀ m, possible L h k m → m ≤ b := by
    rintro m ⟨p,f,s,d,g⟩
    exact v _ (u _ s) d f m g
  have a := peak (vacant L h k) w
  rw [record,dite_eq_left a]
  exact choose_spec a
end
end Galleries

/- GalleryWorkshop -/
namespace Galleries
open Classical
noncomputable section
universe u v
variable {X : Type u} {l : List (Plot X)} {m n : Nat} {p q : Plot X}

theorem art.atom (a : p ∈ l) : art l 0 p := mask.base a

theorem art.pad (h : art l m p) (e : m ≤ n) : art l n p := by
  induction e with
  | refl => exact h
  | step _ a => exact mask.base (Or.inl a)

theorem art.all (l : List (Plot X)) (n : Nat) : art l n (fun _ _ => True) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e]
  exact .full

theorem art.take (a : art l n p) (b : art l n q) : art l n (meet p q) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e] at a b ⊢
  exact .stack a b

theorem art.reflect (a : art l n p) : art l n (turn p) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e] at a ⊢
  exact .flip a

theorem art.neg (a : art l n p) : art l n (negative p) := by
  obtain ⟨_,e⟩ := maskAt l n
  rw [e] at a ⊢
  exact .invert a

theorem art.via (a : art l n p) (b : art l n q) : art l (n+1) (join p q) :=
  mask.base (Or.inr ⟨p,q,a,b,rfl⟩)

theorem art.sameAs (a : art l n p) (b : ∀ x y, p x y ↔ q x y) : art l n q := by
  have e : p = q := funext fun x => funext fun y => propext (b x y)
  exact e ▸ a

theorem art.every {Y : Type v} (s : List Y) (f : Y → Plot X)
    (h : ∀ i ∈ s, art l n (f i)) :
    art l n (fun x y => ∀ i ∈ s, f i x y) := by
  induction s with
  | nil => exact (art.all _ _).sameAs fun _ _ => by simp
  | cons i s u =>
    apply ((h i List.mem_cons_self).take (u (fun j v => h _ (List.mem_cons_of_mem _ v)))).sameAs
    simp [meet]

theorem art.only (a : art l n Eq) (b : art l n p) : art l (n+1) (face (fun x => p x x)) := by
  apply ((a.take b).via (art.all _ _)).sameAs
  simp [join,meet,face]
end
end Galleries

/- GalleryCanvas -/
namespace Galleries
open Classical
noncomputable section
attribute [local irreducible] swatches backgrounds depth

abbrev printAt := art backgrounds

theorem colours : printAt 0 same :=
  art.atom (by unfold backgrounds;exact List.mem_cons_of_mem _ List.mem_cons_self)

theorem component {p : Plot Image} (i : Space) (h : p ∈
    (cells.map (pixel i)) ++ (cells.flatMap fun j => cells.map (merge i j)) ++
    swatches.map (matchAt i)) : printAt 0 p := by
  apply art.atom
  unfold backgrounds
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩))

theorem samples (i j) : printAt 0 (pixel i j) :=
  component i (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)))

theorem overlay (i j k) : printAt 0 (merge i j k) :=
  component i (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩)))

theorem tint (i) {f} (a : f ∈ swatches) : printAt 0 (matchAt i f) :=
  component i (List.mem_append_right _ (List.mem_map.mpr ⟨f,a,rfl⟩))

theorem across (P : Space → Prop) :
    printAt 0 (fun x y => ∀ i, P i → x.1 i = y.1 i) := by
  let m := cells.filter (fun i => decide (P i))
  apply (art.every m (fun i => pixel i i) (fun _ _ => samples _ _)).sameAs
  simp [m,cells,pixel]

theorem identical : printAt 0 Eq := by
  apply (colours.take (across fun _ => True)).sameAs
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [meet,same,funext_iff,and_comm]
end
end Galleries

/- GalleryPost -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Letter attach plain Parcel Drawer Tray Office)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses

def draw : Letter → Tile :=
  Letter.rec (motive_1:=fun _ => Tile) (motive_2:=fun _ => Tile → Tile)
    (fun n a _ f => f (.pixel a n)) id (fun _ _ x h t => .lay x (h t))

def mail : Tile → Letter
  | .pixel a n => plain n a
  | .lay x y => attach (mail x) (mail y)

@[simp] theorem added (x y) : draw (attach x y) = .lay (draw x) (draw y) := by
  cases y
  rfl

@[simp] theorem drawMail (x) : draw (mail x) = x := by
  induction x with
  | pixel => rfl
  | lay _ _ a b => rw [mail,added,a,b]

@[simp] theorem mailDraw (x) : mail (draw x) = x :=
  Letter.rec (motive_1:=fun s => mail (draw s) = s)
    (motive_2:=fun l => ∀ n a, mail (draw (.send n a l)) = .send n a l)
    (fun n a _ f => f n a)
    (fun _ _ => rfl)
    (fun x l p q n a => by
      change mail (draw (attach x (.send n a l))) = _
      rw [added,mail,p,q]
      rfl) x

theorem mailEq {x y} : mail x = mail y ↔ x = y :=
  ⟨fun e => by simpa only [drawMail] using congrArg draw e,congrArg mail⟩

def back.{u} (p : Filter.{u}) : Parcel.{u} :=
  ⟨sample p.tone,p.trail,p.target,p.apply,p.ground⟩

def ink.{u} (p : Parcel.{u}) : Filter.{u} :=
  ⟨p.contents.1,p.output,p.spare,p.reader,p.contents.2,p.history⟩

def recover (s : Palette) : Tray := fun b =>
  ⟨mail (s.images b),s.light b,back (s.matte b),back (s.silk b),back (s.satin b),back (s.gloss b)⟩

def paint (s : Tray) : Palette :=
  ⟨fun b => draw (s b).id,fun b => (s b).credit,fun b => ink (s b).first,
   fun b => ink (s b).second,fun b => ink (s b).third,fun b => ink (s b).fourth⟩

@[simp] theorem repainted (s) : paint (recover s) = s := by
  simp only [paint,recover,drawMail];rfl

@[simp] theorem recovered (s) : recover (paint s) = s := by
  funext b
  simp only [paint,recover,mailDraw];rfl
end
end Galleries

/- GalleryTools -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Drawer Lens scans Letter)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def adapt (f : Lens) : Swatch := fun x => draw (f (recover x))

def represents (l : List Lens) (s : List Swatch) :=
  ∀ f ∈ l, adapt f ∈ s

theorem represents.add {l m s t} (a : represents l s) (b : represents m t) :
    represents (l++m) (s++t) := by
  intro f w
  rcases List.mem_append.mp w with e|e
  · exact List.mem_append_left _ (a _ e)
  exact List.mem_append_right _ (b _ e)
universe u
variable {A : Type u}

def look (r : Drawer → Drawer → List Letter) (i j : Bool) (n : Nat) : Lens :=
  fun t => ((r (t i) (t j))[n]?).getD (Exchanges.address 0)

def pick (s : Palette → Duo A) (tools : List (Tool A)) (i j : Bool) (k : Nat) : Swatch :=
  fun t => ((tools[k]?).getD (fun _ _ => grey 0)) (s t i) (s t j)

theorem included {s : Palette → Duo A} {tools : List (Tool A)} {i j k}
    (h : k < tools.length) : pick s tools i j k ∈ options s tools := by
  have b (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  exact List.mem_flatMap.mpr ⟨_,List.getElem_mem h,List.mem_flatMap.mpr
    ⟨i,b i,List.mem_map.mpr ⟨j,b j,by funext t;simp [pick,h]⟩⟩⟩

theorem decode {r n} {s : Palette → Duo A} {tools : List (Tool A)} (indices : List Nat)
    (w : ∀ a ∈ indices, a < tools.length)
    (e : ∀ i j, (List.range n).map (fun k => adapt (look r i j k)) =
      indices.map (pick s tools i j)) :
    represents (scans r n) (options s tools) := by
  intro f h
  obtain ⟨i,_,v⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,a⟩ := List.mem_flatMap.mp v
  obtain ⟨k,b,rfl⟩ := List.mem_map.mp a
  have t := List.mem_map_of_mem (f:=fun k => adapt (look r i j k)) b
  rw [e] at t
  obtain ⟨u,c,d⟩ := List.mem_map.mp t
  exact d ▸ included (s:=s) (i:=i) (j:=j) (w _ c)
end
end Galleries

/- GalleryConcordance -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Drawer Parcel Item sectionView survey upstairs)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

abbrev toneIds := [0,3,4,1,2,9,10,6,5,7,11,8]

abbrev mediaIds := [0,2,1,5,3,4,7,8,9,6]

abbrev dyesOrder := mediaIds.map (24+·) ++ toneIds.flatMap (fun i => [i,12+i])

abbrev glazeOrder := toneIds ++ mediaIds.map (12+·)

theorem basic.{u} (s : Palette → Duo Filter.{u}) (p : Drawer → Parcel.{u})
    (e : ∀ t i, p (recover t i) = back (s t i))
    (a : Item.{u} → Exchanges.Letter) (b : Item.{u+1} → Exchanges.Letter) :
    represents (sectionView p (survey a b) 34)
      (options s (dyes (draw ∘ a) (draw ∘ b))) := by
  apply decode dyesOrder
  · change ∀ i ∈ dyesOrder, i < 34
    decide
  intro i j
  unfold adapt look
  simp only [e]
  rfl

theorem coat.{u,v} (s : Palette → Duo Filter.{u}) (p : Drawer → Parcel.{u})
    (e : ∀ t i, p (recover t i) = back (s t i))
    (a : Item.{max u v} → Exchanges.Letter) (b : Item.{max u v+1} → Exchanges.Letter) :
    represents (sectionView p (upstairs.{u,v} a b) 22)
      (options s (glazing.{u,v} (draw ∘ a) (draw ∘ b))) := by
  apply decode glazeOrder
  · change ∀ i ∈ glazeOrder, i < 22
    decide
  intro i j
  unfold adapt look
  simp only [e]
  rfl
end
end Galleries

/- GalleryRoots -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Lens labels fixed scans)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def constant (i : Nat) : Swatch := fun _ => (standards[i]?).getD (grey 0)

theorem fixedSwatches : represents (Exchanges.fixed.map (fun p _ => p))
    (standards.map (fun a _ => a)) := by
  let ids := [4,3,1,0,2,8,7,9,5,6,13,14,15,10,11,12]
  have h : (Exchanges.fixed.map (fun p _ => p)).map adapt = ids.map constant := by rfl
  intro f b
  have t := List.mem_map_of_mem (f:=adapt) b
  rw [h] at t
  obtain ⟨i,a,rfl'⟩ := List.mem_map.mp t
  have u : ∀ i ∈ ids, i < standards.length := by decide
  rw [← rfl']
  exact List.mem_map.mpr ⟨_,List.getElem_mem (u _ a),by funext t;simp [constant,u _ a]⟩

abbrev lightOrder := [8,8,9,0,2,3,4,1,5,11,10,12,13]

abbrev pictures : List (Tool Tile) := [fun a _ => a,Tile.lay]

abbrev levels := blend.map (fun f a b => grey (f a b))

theorem lampTable (i j) : (List.range 16).map (fun k => adapt (look labels i j k)) =
    [pick Palette.images pictures i j 0, pick Palette.images pictures i j 1,
     pick Palette.images pictures j i 0] ++
    [pick Palette.light levels i j 8, pick Palette.light levels j i 8] ++
    (lightOrder.drop 2).map (pick Palette.light levels i j) := by
  change (fun t => draw (mail (t.images i))) ::
    (fun t => draw (Exchanges.attach (mail (t.images i)) (mail (t.images j)))) ::
    (fun t => draw (mail (t.images j))) ::
    ((List.range 16).drop 3).map (fun k => adapt (look labels i j k)) = _
  simp only [added,drawMail]
  rfl

theorem allPrimary : represents ((Exchanges.fixed.map (fun p _ => p)) ++ scans labels 16) primary := by
  intro f h
  unfold primary
  rcases List.mem_append.mp h with e|e
  · exact List.mem_append_left _ (List.mem_append_left _ (fixedSwatches _ e))
  obtain ⟨i,_,v⟩ := List.mem_flatMap.mp e
  obtain ⟨j,_,a⟩ := List.mem_flatMap.mp v
  obtain ⟨k,b,rfl⟩ := List.mem_map.mp a
  have t := List.mem_map_of_mem (f:=fun k => adapt (look labels i j k)) b
  rw [lampTable] at t
  change adapt (look labels i j k) ∈ _
  rcases List.mem_append.mp t with g|g
  · rcases List.mem_append.mp g with w|w
    · apply List.mem_append_left
      apply List.mem_append_right
      simp only [List.mem_cons,List.not_mem_nil,or_false] at w
      rcases w with w|w|w <;> rw [w] <;> exact included (by decide)
    apply List.mem_append_right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with w|w <;> rw [w] <;> exact included (by decide)
  obtain ⟨u,c,d⟩ := List.mem_map.mp g
  have w : ∀ i ∈ lightOrder.drop 2, i < levels.length := by decide
  exact List.mem_append_right _ (d ▸ included (s:=Palette.light) (i:=i) (j:=j) (w _ c))
end
end Galleries

/- GalleryMatch -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Drawer lo mid high top last)
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

theorem everyLens : represents Exchanges.lenses swatches :=
  (((((((((((((allPrimary.add
    (basic Palette.matte Drawer.first (fun _ _ => rfl) lo mid)).add
    (basic Palette.silk Drawer.second (fun _ _ => rfl) mid high)).add
    (basic Palette.satin Drawer.third (fun _ _ => rfl) high top)).add
    (basic Palette.gloss Drawer.fourth (fun _ _ => rfl) top last)).add
    (coat.{0,0} Palette.matte Drawer.first (fun _ _ => rfl) lo mid)).add
    (coat.{0,1} Palette.matte Drawer.first (fun _ _ => rfl) mid high)).add
    (coat.{1,1} Palette.silk Drawer.second (fun _ _ => rfl) mid high)).add
    (coat.{0,2} Palette.matte Drawer.first (fun _ _ => rfl) high top)).add
    (coat.{1,2} Palette.silk Drawer.second (fun _ _ => rfl) high top)).add
    (coat.{2,2} Palette.satin Drawer.third (fun _ _ => rfl) high top)).add
    (coat.{0,3} Palette.matte Drawer.first (fun _ _ => rfl) top last)).add
    (coat.{1,3} Palette.silk Drawer.second (fun _ _ => rfl) top last)).add
    (coat.{2,3} Palette.satin Drawer.third (fun _ _ => rfl) top last)).add
    (coat.{3,3} Palette.gloss Drawer.fourth (fun _ _ => rfl) top last)
end
end Galleries

/- GalleryMove -/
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

/- GalleryTrace -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Office Test checks read Slot)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses checks

def prints (n : Nat) (p : Test) :=
  printAt n (face (fun x => p (office x)))

def copies (n : Nat) (l : List Test) := ∀ p ∈ l, prints n p

theorem initial : copies 1 checks := by
  intro p b
  unfold checks at b
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp b
  rcases List.mem_append.mp e with s|s
  · obtain ⟨f,h,rfl⟩ := List.mem_map.mp s
    have z := tint (enlarge i) (everyLens f h)
    apply (identical.only z).sameAs
    intro x _
    exact (mailEq (x:=x.1 (enlarge i)) (y:=draw (f (recover x.2)))).symm.trans
      (by rw [mailDraw];rfl)
  obtain ⟨j,_,k⟩ := List.mem_flatMap.mp s
  rcases List.mem_cons.mp k with rfl|t
  · apply (identical.only (samples (enlarge i) (enlarge j))).sameAs
    exact fun _ _ => mailEq.symm
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp t
  apply (identical.only (overlay (enlarge i) (enlarge j) (enlarge m))).sameAs
  intro x y
  exact (mailEq (x:=x.1 (enlarge i)) (y:=Tile.lay (x.1 (enlarge j)) (x.1 (enlarge m)))).symm.trans
    (by rw [mail];rfl)

theorem agree {l : List Test} {n} (w : copies n l) (r : Office) :
    prints n (fun s => read l s = read l r) := by
  let F (p : Test) := if p r then face (fun x => p (office x))
    else negative (face (fun x => p (office x)))
  have a (p) (v : p ∈ l) : printAt n (F p) := by
    unfold F
    split
    · exact w _ v
    exact art.neg (w _ v)
  apply (art.every l F a).sameAs
  intro x y
  have b (p : Test) : F p x y ↔ (p (office x) ↔ p r) := by
    by_cases e : p r <;> simp [F,e,face,negative]
  constructor
  · intro h
    apply List.filter_congr
    intro p u
    exact decide_eq_decide.mpr ((b p).mp (h p u))
  exact fun h p v => (b p).mpr (Exchanges.readEq h v)

theorem chip {l : List Test} {n} (w : copies n l) (c : List Test) :
    prints n (fun s => read l s = c) := by
  by_cases e : ∃ r, read l r = c
  · obtain ⟨r,rfl⟩ := e
    exact agree w _
  apply art.sameAs (blank _ _)
  exact fun _ _ => ⟨False.elim,fun v => e ⟨_,v⟩⟩
end
end Galleries

/- GalleryTwo -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Office Test Direction move)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses Exchanges.checks
variable {n : Nat} {p : Test}

theorem prints.extend (a : prints n p) {m} (b : n ≤ m) : prints m p :=
  art.pad a b

theorem prints.first (a : prints n p) (d : Direction) :
    prints (n+1) (fun x => ∃ y, move d x y ∧ p y) := by
  apply (((line0 d).pad (Nat.zero_le n)).via a).sameAs
  intro x _
  constructor
  · rintro ⟨y,b,e⟩
    exact ⟨_,acts b,e⟩
  rintro ⟨y,b,e⟩
  exact ⟨_,realizes b,show p (office (replace x y)) from by rw [replaced];exact e⟩

theorem prints.second (a : prints n p) (d : Direction) :
    prints (n+2) (fun x => ∃ y z, y ≠ z ∧ (move d x y ∧ p y) ∧ (move d x z ∧ p z)) := by
  have link := (line0 d).pad (Nat.zero_le n)
  have distinct := link.take (identical.neg.pad (Nat.zero_le n))
  have two := (art.pad a (Nat.le_succ n)).take (distinct.via a)
  apply ((link.pad (Nat.le_succ n)).via two).sameAs
  intro x _
  constructor
  · rintro ⟨y,g,h,z,⟨u,v⟩,b⟩
    exact ⟨_,_,fun e => v (separate u e),⟨acts g,h⟩,acts (walk g u),b⟩
  rintro ⟨y,z,w,⟨a,b⟩,c,e⟩
  have d1 := realizes a
  have d2 := realizes c
  have v : replace x y ≠ replace x z := fun t => w
    ((replaced x y).symm.trans ((congrArg office t).trans (replaced x z)))
  refine ⟨_,d1,?_,_,⟨walk (turnLine d1) d2,v⟩,?_⟩
  · change p (office (replace x y))
    rwa [replaced]
  change p (office (replace x z))
  rwa [replaced]

theorem refine {l} (u : copies n l) : copies (n+2) (Exchanges.refine l) := by
  intro f a
  rcases List.mem_append.mp a with e|e
  · exact (u _ e).extend (Nat.le_add_right _ _)
  obtain ⟨d,_,t⟩ := List.mem_flatMap.mp e
  obtain ⟨c,_,v⟩ := List.mem_flatMap.mp t
  have b := chip u c
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl
  · exact (b.first d).extend (Nat.le_succ _)
  exact b.second d

theorem layoutTests (m : Nat) : copies (1+2*m) (Exchanges.tests m) := by
  induction m with
  | zero => exact initial
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Exchanges.tests]
    exact refine ih
end
end Galleries

/- GalleryPair -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (Office Test rounds tests hue read start address rear front)
attribute [local irreducible] swatches backgrounds depth rounds Exchanges.lenses Exchanges.checks Parity.depth

abbrev layers := 1+2*rounds

theorem saturated {p : Test}
    (e : ∀ x y, hue rounds x = hue rounds y → (p x ↔ p y)) : prints layers p := by
  let colours := (Exchanges.sublists (tests rounds)).filter
    (fun c => decide (∃ x, hue rounds x = c ∧ p x))
  have a := art.every colours
    (fun c => negative (face (fun x => hue rounds (office x) = c)))
    (l:=backgrounds) (n:=layers) (fun c _ => art.neg (chip (layoutTests _) c))
  apply a.neg.sameAs
  intro x z
  change (¬∀ c ∈ colours, ¬ hue rounds (office x) = c) ↔ p (office x)
  constructor
  · intro b
    apply Classical.byContradiction
    intro u
    apply b
    intro c h q
    obtain ⟨y,r,v⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    exact u ((e _ _ (q.trans r.symm)).mpr v)
  intro y w
  apply w _ _ rfl
  exact List.mem_filter.mpr ⟨Exchanges.keepRead _ _,decide_eq_true ⟨_,rfl,y⟩⟩

theorem asStart (i) : office (solid i) = start i := rfl

def signal (g : Locks.Gate) : Test :=
  fun s => Exchanges.linked g (Exchanges.showAt front s)

theorem forge {g} (a : Spectrum.binary g) : prints layers (signal g) :=
  saturated fun _ _ h => Exchanges.translation (Exchanges.circuit a) front Exchanges.frontOk _ _
    (Exchanges.earlier h (Nat.le_trans (Nat.le_add_right _ 18) Exchanges.allowance))

theorem mixed {g : Locks.Gate} {x : Image} {i j}
    (a : (solid i).1 0 = x.1 0)
    (b : ∀ k, k ≠ 0 → x.1 k = (solid j).1 k) :
    signal g (office x) ↔ g i j := by
  have u : (office x).slot 0 = address i := by
    change mail (x.1 0) = _
    rw [← a];rfl
  have v (k) : (Exchanges.showAt rear (office x)).1 k = Parity.natKey j := by
    have r : enlarge (rear k) ≠ 0 := fun h =>
      Nat.succ_ne_zero _ (congrArg (fun m : Space => m.val) h)
    change Exchanges.send (mail (x.1 (enlarge (rear k)))) = _
    rw [b _ r]
    exact Exchanges.parcelKey j
  have w := Exchanges.rearSlot v
  have p := Caucus.result (g:=g) (Exchanges.frontSlot u) w
  exact ⟨fun t => p.mp t.2,fun t => ⟨⟨_,w⟩,p.mpr t⟩⟩

def pair (g : Locks.Gate) : Plot Image :=
  join (pixel 0 0) (meet (face (fun x => signal g (office x)))
    (fun x y => ∀ k, k ≠ 0 → x.1 k = y.1 k))

theorem printed {g} (a : Spectrum.binary g) : printAt (layers+1) (pair g) :=
  ((samples _ _).pad (Nat.zero_le _)).via
    (art.take (forge a) ((across _).pad (Nat.zero_le _)))

theorem answer {g} (i j) : pair g (solid i) (solid j) ↔ g i j := by
  constructor
  · rintro ⟨x,a,t,b⟩
    exact (mixed a b).mp t
  intro z
  let x : Image := (fun k => if k = 0 then grey i else grey j,clear)
  have a : (solid i).1 0 = x.1 0 := rfl
  have b : ∀ k, k ≠ 0 → x.1 k = (solid j).1 k := fun k h => by simp [x,solid,h]
  exact ⟨x,a,(mixed a b).mpr z,b⟩
end
end Galleries

/- GalleryExposure -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (rounds start hue eligible)
attribute [local irreducible] swatches backgrounds depth rounds Exchanges.lenses Exchanges.checks Parity.depth

theorem stripTest : printAt 1 (face (fun x => ∃ i, x = solid i)) := by
  have u : printAt 0 calibrate := art.atom (by unfold backgrounds;exact List.mem_cons_self)
  apply (u.reflect.via (art.all _ _)).sameAs
  intro x _
  constructor
  · rintro ⟨y,a,_⟩
    exact ⟨_,a⟩
  rintro ⟨i,rfl⟩
  exact ⟨(fun _ => grey 0,{clear with light := fun _ => i}),rfl,trivial⟩

def together (j k : Nat) := hue rounds (start k) = hue rounds (start j)

def patch (j : Nat) : Plot Image :=
  face fun x => ∃ k, x = solid k ∧ together j k

theorem patchTest (j) : printAt layers (patch j) := by
  have a := agree (layoutTests rounds) (start j)
  apply ((stripTest.pad (Nat.le_add_right 1 _)).take a).sameAs
  intro x _
  constructor
  · rintro ⟨⟨k,rfl⟩,b⟩
    exact ⟨k,rfl,by rw [together,← asStart k];exact b⟩
  rintro ⟨k,rfl,b⟩
  exact ⟨⟨k,rfl⟩,by rw [together,← asStart k] at b;exact b⟩

def reach (g : Locks.Gate) (j : Nat) := join (pair g) (patch j)

def expose (g : Locks.Gate) (j : Nat) := meet (reach g j) (turn (reach g j))

def active (g : Locks.Gate) (j i : Nat) := ∃ k, together j k ∧ g i k

theorem attainable {g} (a : Spectrum.binary g) (j) : printAt (layers+2) (expose g j) := by
  have t := (printed a).via ((patchTest j).pad (Nat.le_succ _))
  exact t.take t.reflect

theorem exposure {g} {j i y} : reach g j (solid i) y ↔ active g j i := by
  constructor
  · rintro ⟨_,a,k,rfl,b⟩
    exact ⟨k,b,(answer _ _).mp a⟩
  rintro ⟨k,b,a⟩
  exact ⟨_,(answer _ _).mpr a,k,rfl,b⟩

theorem drawn {g j} (c) :
    project solid (expose g j) c ↔ active g j c.1 ∧ active g j c.2 :=
  and_congr exposure exposure

theorem pairs (k) : 2^k ≤ arrangements (k+1) := by
  induction k with
  | zero => decide
  | succ k h =>
    rw [Nat.pow_succ,arrangements]
    exact Nat.mul_le_mul h (by omega)

theorem supplies (m n : Nat) (h : m+4 ≤ n) : 1+2*2^m+2 ≤ arrangements n := by
  cases n with
  | zero => omega
  | succ k =>
    apply Nat.le_trans _ (pairs k)
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+3 ≤ k by omega)
    rw [Nat.pow_add] at a
    have v : 0 < 2^m := Nat.pow_pos (by decide)
    omega

set_option exponentiation.threshold 262144 in
theorem enough : layers+2 ≤ depth := by
  delta depth layers rounds
  exact supplies (2^18) (2^25) (by decide)
end
end Galleries

/- GallerySpan -/
namespace Galleries
open Classical
noncomputable section
open Exchanges (eligible)
attribute [local irreducible] swatches backgrounds depth Exchanges.rounds Exchanges.lenses
  Exchanges.checks Parity.depth TreeColors.hundredSecondEntry

def cover (H : Nat → Nat) (i k : Nat) := i ≤ H ((k+1)*(k+1))

theorem down (H) (j) : lower (project solid (expose (cover H) j)) := by
  intro a b i k p u v
  obtain ⟨⟨r,d,h⟩,⟨s,e,t⟩⟩ := (drawn _).mp p
  exact (drawn _).mpr ⟨⟨r,d,Nat.le_trans u h⟩,s,e,Nat.le_trans v t⟩

theorem within {j} (H) (b : eligible j) : bounded (project solid (expose (cover H) j)) := by
  obtain ⟨m,a⟩ := b
  obtain ⟨n,w⟩ := Parity.ceil (fun k => H ((k+1)*(k+1))) (List.range m)
  refine ⟨n,?_⟩
  intro c u
  obtain ⟨⟨r,s,h⟩,⟨p,t,e⟩⟩ := (drawn c).mp u
  exact ⟨Nat.lt_of_le_of_lt h (w r (List.mem_range.mpr (a r s))),
         Nat.lt_of_le_of_lt e (w p (List.mem_range.mpr (a p t)))⟩

theorem square {H : Nat → Nat} {j} (a : Spectrum.binary (cover H)) (b : eligible j) :
    (H ((j+1)*(j+1))+1)^2 ≤ score := by
  let k := H ((j+1)*(j+1))+1
  have r (c : Cell) (s : c ∈ grid k) : project solid (expose (cover H) j) c := by
    obtain ⟨u,v⟩ := inGrid.mp s
    exact (drawn _).mpr ⟨⟨j,rfl,Nat.le_of_lt_succ u⟩,j,rfl,Nat.le_of_lt_succ v⟩
  have p := deal (ordered k) (fun c h => (inGrid.mp h).2) (down H j) r
  have t : possible backgrounds solid depth (grid k).length :=
    ⟨_,_,(attainable a j).pad enough,⟨down H j,within H b⟩,p⟩
  have w := (optimum backgrounds solid depth).2 _ t
  rw [gridArea] at w
  rw [Nat.pow_two]
  exact w

theorem longAddress : ∃ j, eligible j ∧ TreeColors.hundredSecondEntry ≤ (j+1)*(j+1) := by
  obtain ⟨l,n,e⟩ := Exchanges.listAll
  have u := TreeColors.hundredSecondExact n e
  have b : l ≠ [] := by
    intro z
    have g := TreeColors.hundredSecondLarge
    rw [u,z] at g
    contradiction
  obtain ⟨j,h,q⟩ := Exchanges.peak l id b
  have d : l.length ≤ j+1 := by
    rw [← List.length_range (n:=j+1)]
    exact n.length_le_of_subset (fun {i} v => List.mem_range.mpr (Nat.lt_succ_of_le (q i v)))
  refine ⟨j,(e j).mp h,?_⟩
  rw [u]
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul d d)

theorem exceeds {H} (a : Spectrum.binary (cover H)) :
    ∃ y, TreeColors.hundredSecondEntry ≤ y ∧ (H y+1)^2 ≤ score := by
  obtain ⟨j,b,e⟩ := longAddress
  exact ⟨_,e,square a b⟩
end
end Galleries

/- ZenithRules -/
namespace Zenith
open Classical
noncomputable section
open Orbit (Climb Turn)
open Substitution (Shift)

abbrev Drive := Climb → Climb

def cycles (f : Drive) (s : Climb) : Nat → Climb
  | 0 => s
  | n+1 => f (cycles f s n)

def surge (f : Drive) (s : Climb) (w : Turn) (v : Shift) (u : Strata.Update)
    (t : Spectrum.Map) (p : Nat → Nat) (x : Nat) :=
  cycles f s (p x) w v u t p x

def flight := surge (surge Orbit.beyond) Substitution.cross Strata.ring
  Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def height (p : Nat → Nat) (x : Nat) := p (flight (Apogee.height p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p ((j+1)*(j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ Galleries.cover limit i j := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Zenith

/- HarmonicsZenith -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.zn_cycles {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) (wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires Clock (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))))))) e (fun _ _ => @Zenith.cycles) 2320 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := h5.map h5
    let h7 := h6.map h6
    let h10 := h7.map (h6.map (Form.num.map h6))
    let h11 := e.with h10
    let h12 := h11.with h7
    let h13 := h12.with h6
    let h16 := ((h10.here e).under h7).under h6
    let h18 := (h7.here h11).under h6
    let h20 := h6.here h12
    let h27 := h13.with Form.num
    let h29 := h18.under Form.num
    let h32 := ((h16.under Form.num).ap h29).ap (h20.under Form.num)
    let h33 := Form.num.here h13
    let h41 := h7.every (h6.every (Form.num.every ((h32.ap (h33.succ)).test (h29.ap (h32.ap h33)))))
    refine h10.solve ((h7.every (h6.every ((((h16.ap h18).ap h20).ap (Gate.nat 0 h13)).test h20))).and h41) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Zenith.cycles.eq_2,b,← h]
    rintro rfl
    exact ⟨Zenith.cycles.eq_1,Zenith.cycles.eq_2⟩
  decide

theorem Gate.zn_surge {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) (wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))))) e (fun _ _ => @Zenith.surge) 2550 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := h5.map h5
    let h7 := h6.map h6
    let h8 := e.with h7
    let h9 := h8.with h6
    let h10 := h9.with h5
    let h11 := h10.with h4
    let h12 := h11.with h3
    let h13 := h12.with h2
    let h14 := h13.with h1
    let h24 := (((((((h7.here e).under h6).under h5).under h4).under h3).under h2).under h1).under Form.num
    let h32 := ((((((h6.here h8).under h5).under h4).under h3).under h2).under h1).under Form.num
    let h35 := (h1.here h13).under Form.num
    let h36 := Form.num.here h14
    let h44 := (((((h5.here h9).under h4).under h3).under h2).under h1).under Form.num
    let h50 := ((((h4.here h10).under h3).under h2).under h1).under Form.num
    let h55 := (((h3.here h11).under h2).under h1).under Form.num
    let h56 := ((((((Gate.zn_cycles (h14.with Form.num)).ap h24).ap h32).ap (h35.ap h36)).ap h44).ap h50).ap h55
    let h63 := Form.num.abstract Form.num (((h56.ap (((h2.here h12).under h1).under Form.num)).ap h35).ap h36)
    let h69 := h6.abstract h6 (h5.abstract h5 (h4.abstract h4 (h3.abstract h3 (h2.abstract h2 (h1.abstract h1 h63)))))
    exact (h7.abstract h7 h69)
  decide

theorem Gate.zn_flight {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Zenith.flight) 2705 := by
  apply Gate.grow
  · let h1 := Gate.zn_surge e
    let h9 := Gate.sp_chorus e
    let h12 := h9.ap (Gate.cad_sweep e)
    let h14 := Gate.cad_flight e
    let h15 := (((((h1.ap (h1.ap (Gate.or_beyond e))).ap (Gate.su_cross e)).ap (Gate.st_ring e)).ap h9).ap h12).ap h14
    exact h15
  decide

theorem Gate.zn_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Zenith.height) 2860 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.zn_flight h3).ap ((Gate.ap_height h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.zn_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Zenith.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h21 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h24 := ((Gate.zn_height h4).ap h6).ap (((Gate.l_mul h4).ap h21).ap h21)
    let h25 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h24
    let h29 := Form.num.map Form.truth
    exact (Form.num.abstract h29 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h25))))
  decide
end
end Harmonics

/- ZenithGrowth -/
namespace Zenith
open Classical
noncomputable section
open Orbit (Climb Turn expands)
open Chime TreeColors Spectrum Strata Substitution

theorem encoded : Spectrum.binary (Galleries.cover limit) :=
  fromBox condition (Harmonics.Gate.zn_condition Harmonics.desk Harmonics.Form.num) _ answers

structure ascends (D : Drive) : Prop where
  again : ∀ {F}, expands F → expands (D F)
  margin : ∀ {F W V U T p x}, expands F → enlarges W → grows V → pushes U → rising T →
    fast p → 256 ≤ x → 2 * F W V U T p x < D F W V U T p x
variable {D : Drive} {F : Climb} {W : Turn} {V : Shift} {U : Update} {T : Map}
  {p : Rate} {n m x : Nat}

theorem ascends.each (a : ascends D) (b : expands F) (n) :
    expands (cycles D F n) := by
  induction n with
  | zero => exact b
  | succ _ g => exact a.again g

theorem ascends.order (a : ascends D) (b : expands F) (w : enlarges W)
    (g : grows V) (l : pushes U) (u : rising T) (s : fast p) (h : 256 ≤ x) (c : n ≤ m) :
    cycles D F n W V U T p x ≤ cycles D F m W V U T p x := by
  induction c with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have e := a.margin (a.each b k) w g l u s h
    rw [cycles]
    omega

theorem ascends.higher (a : ascends D) (b : expands F) (w : enlarges W)
    (g : grows V) (l : pushes U) (u : rising T) (s : fast p) (h : 256 ≤ x) (c : n < p x) :
    2 * cycles D F n W V U T p x < surge D F W V U T p x :=
  Nat.lt_of_lt_of_le (a.margin (a.each b n) w g l u s h) (a.order b w g l u s h (n:=n+1) c)

theorem ascends.next (a : ascends D) : ascends (surge D) where
  again b := {
    again w := {
      again g := {
        again l := {
          rise := fun u p s x h => ((((a.each b (p x)).again w).again g).again l).rise u p s x h
          carry := fun u v p q s t d x y h z => Nat.le_trans
            (((((a.each b (p x)).again w).again g).again l).carry u v p q s t d x y h z)
            (a.order b w g l u t (Nat.le_trans h z) (d _ _ h z))
          margin := fun u s h => ((((a.each b _).again w).again g).again l).margin u s h
        }
        margin := fun l u s h => (((a.each b _).again w).again g).margin l u s h
      }
      margin := fun g l u s h => ((a.each b _).again w).margin g l u s h
    }
    margin := fun w g l u s h => (a.each b _).margin w g l u s h
  }
  margin b w g l u s h := a.higher b w g l u s h (n:=0) (by have := s _ h; omega)

theorem root : ascends Orbit.beyond where
  again b := b.next
  margin b w g l u s h := b.higher w g l u s h (n:=1) (by have := s _ h;omega)

theorem swift : rising flight :=
  ((((root.next.next.again Orbit.root).again ground).again Strata.base).again diagonal.more).rise
    Cadence.takesOff

theorem lift : lifts flight :=
  ((((root.next.next.again Orbit.root).again ground).again Strata.base).again diagonal.more).carry
    Cadence.takesOff Cadence.carries

theorem oldStage (k) : Apogee.variations k = cycles Orbit.beyond Substitution.cross k := by
  induction k with
  | zero => rfl
  | succ k h => rw [Apogee.variations,cycles,h]

/-- Keep the fast function and its input fixed. -/
theorem stronger (s : fast p) (h : 256 ≤ x) : 2 * Apogee.tune p x < flight p x := by
  unfold Apogee.tune Apogee.part
  rw [oldStage]
  exact root.next.higher Orbit.root ground Strata.base diagonal.more Cadence.takesOff
    s h (n:=1) (by have := s x h;omega)

theorem measure : Spectrum.pays (flight (ArrowRows.step (Summit.count Summit.rank102))) limit :=
  Apogee.measure.raise lift swift
end
end Zenith

/- ZenithVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false
attribute [local irreducible] Galleries.depth Galleries.backgrounds Exchanges.rounds
  hundredSecondEntry hundredThirdEntry

theorem hundredThirdArea {B l} (a : Galleries.diagram B) (s : Galleries.lists B l) :
    Galleries.attained B l.length := Galleries.area a s

theorem hundredThirdGrid (n) :
    Galleries.attained (fun c => c.1 < n ∧ c.2 < n) (n*n) := by
  rw [← Galleries.gridArea]
  refine Galleries.area ⟨?_,n,fun _ h => h⟩ ⟨Galleries.noCopies (Galleries.ordered n),
    fun _ => Galleries.inGrid⟩
  exact fun h a b => ⟨Nat.lt_of_le_of_lt a h.1,Nat.lt_of_le_of_lt b h.2⟩

theorem hundredThirdFinite (k) : Galleries.small (Galleries.printAt k) := Galleries.finite _ k

theorem hundredThirdOptimum :
    Galleries.possible Galleries.backgrounds Galleries.solid Galleries.depth hundredThirdEntry ∧
    ∀ m, Galleries.possible Galleries.backgrounds Galleries.solid Galleries.depth m →
      m ≤ hundredThirdEntry := by
  unfold hundredThirdEntry Galleries.score
  exact Galleries.optimum _ _ _

theorem hundredThirdBudget : 1+2*Exchanges.rounds+2 ≤ Galleries.depth := Galleries.enough

theorem hundredThirdSimulation (k) :
    Galleries.copies (1+2*k) (Exchanges.tests k) := Galleries.layoutTests k

theorem hundredThirdSquare :
    ∃ y, hundredSecondEntry ≤ y ∧ (Zenith.limit y+1)^2 ≤ hundredThirdEntry := by
  unfold hundredThirdEntry
  exact Galleries.exceeds Zenith.encoded

theorem hundredThirdScale {p x} (a : Chime.fast p) (h : 256 ≤ x) :
    2 * Apogee.tune p x < Zenith.flight p x := Zenith.stronger a h
namespace Summit

def rank103 := Zenith.flight (step (count rank102))

theorem area103 {x} (w : fits x hundredSecondEntry) :
    (2^(step (count rank103) x)+2)^2 ≤ hundredThirdEntry := by
  obtain ⟨y,a,e⟩ := hundredThirdSquare
  have b := Zenith.measure ⟨w.1,Nat.le_trans w.2 a⟩
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ b) 2) e

theorem terrace (n : Nat) : n < (n+2)^2 := by
  rw [Nat.pow_two]
  exact Nat.lt_of_lt_of_le (by omega : n < n+2) (Nat.le_mul_of_pos_left _ (by omega))

theorem measured103 {x} (w : fits x hundredSecondEntry) :
    2^(step (count rank103) x) < hundredThirdEntry :=
  Nat.lt_of_lt_of_le (terrace _) (area103 w)

theorem transfer103 {x} (w : fits x hundredSecondEntry) :
    fits (step (count rank103) x) hundredThirdEntry ∧
    step (count rank103) x < hundredThirdEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured103 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank103 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem hundredThirdJump :
    repeatOp unit (Summit.count Summit.rank103 hundredSecondEntry) hundredSecondEntry < hundredThirdEntry :=
  (Summit.transfer103 ⟨hundredSecondLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredThirdWins : hundredSecondEntry < hundredThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredSecondLarge))
    (Fresh.single hundredSecondLarge PlotScale.hundredThirdJump)

theorem hundredThirdLarge : 256 ≤ hundredThirdEntry :=
  Nat.le_trans hundredSecondLarge (Nat.le_of_lt hundredThirdWins)
end
end TreeColors
