import Mergers


/- CaucusSeats -/
namespace Caucus
open Classical
noncomputable section

abbrev Roster := List Nat

abbrev Conflict := Nat → Nat → Prop

abbrev Committee := Nat → Prop

def graph (r : Conflict) := (∀ x, r x x) ∧ ∀ x y, r x y → r y x

def full (r : Conflict) (v : Roster) (s : Committee) :=
  (∀ x ∈ v, ∀ y ∈ v, s x → s y → r x y → x = y) ∧
  ∀ x ∈ v, ∃ y ∈ v, r x y ∧ s y

def distinct (v : Roster) (s t : Committee) := ¬ ∀ i ∈ v, s i ↔ t i

def family (r : Conflict) (v : Roster) (l : List Committee) :=
  (∀ s ∈ l, full r v s) ∧ l.Pairwise (distinct v)

def possible (n k : Nat) :=
  ∃ v : Roster, ∃ r l, v.length = n ∧ v.Nodup ∧ graph r ∧ family r v l ∧ l.length = k

def maximum (n : Nat) :=
  if h : ∃ k, possible n k ∧ ∀ j, possible n j → j ≤ k then choose h else 0
end
end Caucus

/- CaucusPaths -/
namespace Caucus
open Classical
noncomputable section

abbrev Gift.{i} := (A : Type i) × A

abbrev Token := Nat × Gift.{4}

abbrev Index := List Bool → Option Token

def atRoot (a : Token) : Index
  | [] => some a
  | _::_ => none

def divide (x y : Index) : Index
  | [] => none
  | false::s => x s
  | true::s => y s

inductive valid : Index → Prop where
  | one (a) : valid (atRoot a)
  | two {p q} : valid p → valid q → valid (divide p q)

abbrev Dossier := {x // valid x}

def code (a : Token) : Dossier := ⟨_,.one a⟩

def bond (p q : Dossier) : Dossier := ⟨_,.two p.property q.property⟩

abbrev gift.{i} {A : Type i} (x : A) : Gift.{i} := ⟨A,x⟩

def base (v : Gift.{0}) := code (0,gift (ULift.up.{4} v))

def next (v : Gift.{1}) := code (1,gift (ULift.up.{4} v))

def high (v : Gift.{2}) := code (2,gift (ULift.up.{4} v))

def top (v : Gift.{3}) := code (3,gift (ULift.up.{4} v))

def apex {A : Type 4} (a : A) := code (4,gift a)

def mark (i : Nat) := base (gift i)

abbrev Role := Option (Bool × Bool)

def roles : List Role := [none,some (false,false),some (false,true),some (true,false),some (true,true)]

abbrev Profile := Role → Dossier

abbrev Vote := Profile → Prop
end
end Caucus

/- CaucusFields -/
namespace Caucus
open Classical
noncomputable section

structure Page.{i} where
  owner : Gift.{i}
  other : Gift.{i}
  target : Type i
  send : owner.1 → target
  archive : List owner.1
  keys : Bool → Type i

structure Form where
  name : Bool → Dossier
  balance : Bool → Nat
  a : Page.{0}
  b : Page.{1}
  c : Page.{2}
  d : Page.{3}

abbrev Field := Form → Dossier

def column.{i} (z : Page.{i}) : List Gift.{i} :=
  [z.owner,z.other,gift (z.send z.owner.2),gift z.send,gift (z.owner.2,z.other.2),
    gift (fun _ : z.owner.1 => z.owner.2),gift z.archive,gift (z.owner.2::z.archive),
    gift ([] : List (z.keys false)),gift ([] : List (z.keys true))]

def row.{i} (v : Page.{i}) : List (Type i) :=
  let a := v.keys false
  let b := v.keys true
  [a,b,List a,List b,a → b,b → a,a × b,b × a,v.owner.1,v.other.1,v.target]

def lens {A : Type u} (read : A → List Dossier) (atMost : Nat) (k : Form → A) : List Field :=
  (List.range atMost).map fun pos z => ((read (k z))[pos]?).getD (mark 0)

def printed.{i} (id : Gift.{i} → Dossier) (ty : Type i → Dossier)
    (tag : Gift.{i} → Dossier) (v : Page.{i}) : List Dossier :=
  (column v).map id ++ (row v).map ty ++ (column v).map tag

def printHigh.{i,j} (id : Gift.{max i j} → Dossier) (ty : Type (max i j) → Dossier)
    (v : Page.{i}) : List Dossier :=
  (column v).map (fun x => id (gift (ULift.up.{j} x.2))) ++
    (row v).map (fun a => ty (ULift.{j} a))

def aType (A : Type) := next (gift A)

def bType (A : Type 1) := high (gift A)

def cType (A : Type 2) := top (gift A)

def dType (A : Type 3) := apex A

def catalogA :=
  lens (printed base aType (fun x => next (gift x))) 31 Form.a ++
  lens (printHigh.{0,0} base aType) 21 Form.a ++
  lens (printHigh.{0,1} next bType) 21 Form.a ++
  lens (printHigh.{0,2} high cType) 21 Form.a ++
  lens (printHigh.{0,3} top dType) 21 Form.a

def catalogB :=
  lens (printed next bType (fun x => high (gift x))) 31 Form.b ++
  lens (printHigh.{1,1} next bType) 21 Form.b ++
  lens (printHigh.{1,2} high cType) 21 Form.b ++
  lens (printHigh.{1,3} top dType) 21 Form.b

def catalogC :=
  lens (printed high cType (fun x => top (gift x))) 31 Form.c ++
  lens (printHigh.{2,2} high cType) 21 Form.c ++
  lens (printHigh.{2,3} top dType) 21 Form.c

def catalogD :=
  lens (printed top dType apex) 31 Form.d ++
  lens (printHigh.{3,3} top dType) 21 Form.d

def account (x : Form) : List Dossier :=
  let m := x.balance false
  let n := x.balance true
  [x.name false,x.name true] ++ [m,n,m+n,m*n,m-n,n-m,m+1,n+1,m^n,n^m].map mark

def publicFields : List Dossier :=
  [mark 0,mark 1,base (gift True),base (gift False),base (gift true),base (gift false),
   base (gift ()),aType Unit,aType Bool,aType Prop,aType Nat,
   bType Type,cType (Type 1),dType (Type 2),bType Gift.{0},cType Gift.{1},dType Gift.{2}]

def fields := lens account 12 (fun x => x) ++ publicFields.map (fun x _ => x) ++
  catalogA ++ catalogB ++ catalogC ++ catalogD
end
end Caucus

/- CaucusElection -/
namespace Caucus
open Classical
noncomputable section

def dictionary : Nat → List Field
  | 0 => fields
  | n+1 =>
    let l := dictionary n
    fields ++ l.flatMap fun a => l.map fun b z => bond (a z) (b z)

def requests := roles.flatMap fun j => (dictionary roles.length).map fun f => (j,f)

def filed (w : List (Role × Field)) (s : Profile) :=
  ∃ z, ∀ a ∈ w, s a.1 = a.2 z

def district (u : List Role) (s t : Profile) :=
  ∀ j, j ∉ u → s j = t j

def session (v : Roster) (r : Conflict) (u : List Role) (a : Nat → Vote)
    (s : Profile) :=
  ∀ t, district u s t → full r v (fun i => a i t)

def ballot : Nat → Vote → Prop
  | 0, p => ∃ w, (∀ x ∈ w, x ∈ requests) ∧ p = filed w
  | k+1, p =>
    ∃ v r u a, graph r ∧ (∀ i ∈ v, ballot k (a i)) ∧ p = session v r u a

/-- One round for each simple conflict graph on the fields. -/
def rounds := 2^(fields.length * (fields.length-1) / 2)

def delegate (n : Nat) : Profile := fun _ => mark n

def electorate (p : Vote) (l : Roster) :=
  l.Nodup ∧ ∀ i, i ∈ l ↔ p (delegate i)

def size (k : Nat) := ∃ p l, ballot rounds p ∧ electorate p l ∧ l.length = k

def population :=
  if h : ∃ m, size m ∧ ∀ k, size k → k ≤ m then choose h else 0

def total := maximum (3*population)
end
end Caucus

/- ColorCaucus -/
namespace TreeColors

noncomputable def hundredthEntry := Caucus.total
end TreeColors

/- CaucusDelete -/
namespace Caucus
open Classical
noncomputable section

def circle (r : Conflict) (v : Roster) (i : Nat) := v.filter fun x => decide (r i x)

def rest (r : Conflict) (v : Roster) (i : Nat) := v.filter fun x => !decide (r i x)

def seated (l : List Committee) (i : Nat) := l.filter fun s => decide (s i)
variable {r : Conflict} {v : Roster} {s t : Committee} {x i : Nat} {l : List Committee}

theorem inside : x ∈ circle r v i ↔ x ∈ v ∧ r i x := by simp [circle]

theorem outside : x ∈ rest r v i ↔ x ∈ v ∧ ¬ r i x := by simp [rest]

theorem picked : s ∈ seated l i ↔ s ∈ l ∧ s i := by simp [seated]

theorem split (r v i) : (circle r v i).length + (rest r v i).length = v.length := by
  rw [← List.length_append]
  exact (List.filter_append_perm _ _).length_eq

theorem full.forced (f : full r v s) (p : i ∈ v) (a : s i) (q : x ∈ v) (e : r i x) :
    s x ↔ i = x := ⟨fun h => f.1 i p x q a h e,fun h => h ▸ a⟩

theorem full.reduce (f : full r v s) (sym : graph r) (p : i ∈ v) (a : s i) : full r (rest r v i) s := by
  refine ⟨fun x u y b => f.1 x (outside.mp u).1 y (outside.mp b).1,?_⟩
  intro x u
  obtain ⟨w,z⟩ := outside.mp u
  obtain ⟨y,c,d,g⟩ := f.2 x w
  have no : ¬ r i y := by
    intro h
    have e := (f.forced p a c h).mp g
    subst y
    exact z (sym.2 _ _ d)
  exact ⟨y,outside.mpr ⟨c,no⟩,d,g⟩

theorem family.reduce (u : family r v l) (sym : graph r) (p : i ∈ v) :
    family r (rest r v i) (seated l i) := by
  constructor
  · intro s e
    exact (u.1 s (picked.mp e).1).reduce sym p (picked.mp e).2
  have q : (seated l i).Pairwise (distinct v) := u.2.filter _
  apply q.imp_of_mem
  intro s t a b d e
  apply d
  intro x h
  by_cases g : r i x
  · have c := picked.mp a
    have w := picked.mp b
    exact ((u.1 s c.1).forced p c.2 h g).trans ((u.1 t w.1).forced p w.2 h g).symm
  exact e x (outside.mpr ⟨h,g⟩)
end
end Caucus

/- CaucusCount -/
namespace Caucus
open Classical
noncomputable section

theorem extremum (l : List Nat) (f : Nat → Nat) (h : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, f i ≤ f j := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨a,by simp,by simp⟩
    obtain ⟨i,b,c⟩ := ih e
    by_cases d : f a ≤ f i
    · refine ⟨a,by simp,?_⟩
      intro j z
      rcases List.mem_cons.mp z with rfl | y
      · exact Nat.le_refl _
      exact Nat.le_trans d (c j y)
    refine ⟨i,List.mem_cons_of_mem _ b,?_⟩
    intro j z
    rcases List.mem_cons.mp z with rfl | y
    · omega
    exact c j y

theorem frequent (b : Roster) (l : List Committee) (h : b ≠ []) :
    ∃ i ∈ b, ∀ j ∈ b, (seated l j).length ≤ (seated l i).length := by
  obtain ⟨i,a,v⟩ := extremum b (fun j => l.length - (seated l j).length) h
  refine ⟨i,a,?_⟩
  intro j c
  have u := v j c
  have t : (seated l j).length ≤ l.length := List.length_filter_le _ _
  omega

theorem cover (b : Roster) (l : List Committee) (k : Nat)
    (h : ∀ s ∈ l, ∃ i ∈ b, s i)
    (u : ∀ j ∈ b, (seated l j).length ≤ k) :
    l.length ≤ b.length * k := by
  induction b generalizing l with
  | nil =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons s l => simpa using h s (by simp)
  | cons i b ih =>
    let t := l.filter fun s => !decide (s i)
    have w : t.length ≤ b.length * k := by
      apply ih
      · intro s c
        have e : s ∈ l ∧ ¬ s i := by simpa [t] using c
        obtain ⟨j,d,a⟩ := h s e.1
        rcases List.mem_cons.mp d with rfl | y
        · exact (e.2 a).elim
        exact ⟨j,y,a⟩
      intro j c
      have m : t.Sublist l := List.filter_sublist
      exact Nat.le_trans (m.filter (fun s => decide (s j))).length_le
        (u j (List.mem_cons_of_mem _ c))
    have z : (seated l i ++ t).length = l.length := (List.filter_append_perm _ _).length_eq
    rw [List.length_append] at z
    rw [List.length_cons,Nat.succ_mul]
    have := u i (by simp)
    omega

theorem cube (t : Nat) : t^3 ≤ 3^t := by
  induction t with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n+3 =>
      have h := Nat.pow_le_pow_left (show 3*(n+3+1) ≤ 4*(n+3) by omega) 3
      rw [Nat.mul_pow,Nat.mul_pow] at h
      rw [Nat.pow_succ 3 (n+3)]
      omega
end
end Caucus

/- CaucusUpper -/
namespace Caucus
open Classical
noncomputable section

theorem noNames {l : List Committee} (h : l.Pairwise (distinct [])) : l.length ≤ 1 := by
  match l with
  | [] => decide
  | [_] => exact Nat.le_refl _
  | a::b::l => exact ((List.pairwise_cons.mp h).1 b (by simp) (by simp)).elim

theorem upper (v : Roster) {r : Conflict} {l : List Committee} (g : graph r)
    (h : family r v l) : l.length^3 ≤ 3^v.length := by
  by_cases empty : v = []
  · subst v
    exact Nat.le_trans (Nat.pow_le_pow_left (noNames h.2) 3) (by decide)
  obtain ⟨x,p,small⟩ := extremum v (fun i => (circle r v i).length) empty
  have e : x ∈ circle r v x := inside.mpr ⟨p,g.1 _⟩
  have nz : circle r v x ≠ [] := by intro a; rw [a] at e; simp at e
  obtain ⟨y,q,big⟩ := frequent _ l nz
  have member := (inside.mp q).1
  have s := small y member
  have a := split r v y
  have b : 0 < (circle r v x).length := List.length_pos_iff.mpr nz
  have d : (rest r v y).length < v.length := by omega
  have c := upper (rest r v y) g (h.reduce g member)
  have t : ∀ z ∈ l, ∃ i ∈ circle r v x, z i := by
    intro z u
    obtain ⟨i,j,k,w⟩ := (h.1 z u).2 x p
    exact ⟨i,inside.mpr ⟨j,k⟩,w⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (cover _ _ _ t big) 3)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (cube _) c)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
termination_by v.length
end
end Caucus

/- CaucusBlocks -/
namespace Caucus
open Classical
noncomputable section

def block (i j : Nat) := i/3 = j/3

def roster (n : Nat) := List.range (3*n)

def add (n i : Nat) (s : Committee) : Committee :=
  fun j => if j < 3*n then s j else j = 3*n+i

def grow (n : Nat) (l : List Committee) :=
  l.map (add n 0) ++ l.map (add n 1) ++ l.map (add n 2)

def choices : Nat → List Committee
  | 0 => [fun _ => False]
  | n+1 => grow n (choices n)
variable {n i j : Nat} {s t : Committee}

theorem listed : i ∈ roster n ↔ i < 3*n := List.mem_range

theorem full.added (h : full block (roster n) s) (a : i < 3) :
    full block (roster (n+1)) (add n i s) := by
  constructor
  · intro x u y v f g w
    unfold add at f g
    unfold block at w
    split at f <;> split at g
    · exact h.1 x (listed.mpr (by omega)) y (listed.mpr (by omega)) f g w
    all_goals omega
  intro x u
  have z := listed.mp u
  by_cases b : x < 3*n
  · obtain ⟨y,c,d,e⟩ := h.2 x (listed.mpr b)
    have := listed.mp c
    exact ⟨y,listed.mpr (by omega),d,by simpa [add,this]⟩
  exact ⟨3*n+i,listed.mpr (by omega),by unfold block; omega,by simp [add,show ¬3*n+i < 3*n by omega]⟩

theorem inherited (h : distinct (roster n) s t) :
    distinct (roster (n+1)) (add n i s) (add n i t) := by
  intro e
  apply h
  intro x u
  have := listed.mp u
  simpa [add,this] using e x (listed.mpr (by omega))

theorem changed (a : i < 3) (h : i ≠ j) :
    distinct (roster (n+1)) (add n i s) (add n j t) := by
  intro e
  have z := e (3*n+i) (listed.mpr (by omega))
  simp [add,h,show ¬3*n+i < 3*n by omega] at z

theorem mapped {l : List Committee} (h : l.Pairwise (distinct (roster n))) (i : Nat) :
    (l.map (add n i)).Pairwise (distinct (roster (n+1))) :=
  List.pairwise_map.mpr (h.imp fun v => inherited v)

theorem pair (l : List Committee) (a : i < 3) (h : i ≠ j) :
    ∀ s ∈ l.map (add n i), ∀ t ∈ l.map (add n j), distinct (roster (n+1)) s t := by
  intro s u t v
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp u
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp v
  exact changed a h

theorem packed (n : Nat) : family block (roster n) (choices n) := by
  induction n with
  | zero => simp [choices,family,full,roster]
  | succ n ih =>
    rw [choices,grow]
    constructor
    · intro s h
      have ok (i : Nat) (a : i < 3) (b : s ∈ (choices n).map (add n i)) :
          full block (roster (n+1)) s := by
        obtain ⟨x,u,rfl⟩ := List.mem_map.mp b
        exact (ih.1 x u).added a
      simp only [List.mem_append] at h
      rcases h with (u|u)|u
      · exact ok 0 (by decide) u
      · exact ok 1 (by decide) u
      exact ok 2 (by decide) u
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨mapped ih.2 _,mapped ih.2 _,pair _ (by decide) (by decide)⟩,
      mapped ih.2 _,?_⟩
    intro s h
    rcases List.mem_append.mp h with u|u
    · exact pair _ (by decide) (by decide) _ u
    exact pair _ (by decide) (by decide) _ u

theorem count (n : Nat) : (choices n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choices,grow,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem exactMaximum (n : Nat) : maximum (3*n) = 3^n := by
  have a : possible (3*n) (3^n) :=
    ⟨roster n,block,choices n,List.length_range,List.nodup_range,
      ⟨fun _ => rfl,fun _ _ h => Eq.symm h⟩,packed n,count n⟩
  have b : ∀ j, possible (3*n) j → j ≤ 3^n := by
    rintro _ ⟨v,r,l,p,_,g,h,rfl⟩
    have z := upper v g h
    rw [p,Nat.mul_comm 3,Nat.pow_mul] at z
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp z
  unfold maximum
  have e : ∃ k, possible (3*n) k ∧ ∀ j, possible (3*n) j → j ≤ k := ⟨_,a,b⟩
  rw [dite_eq_left e]
  exact Nat.le_antisymm (b _ (choose_spec e).1) ((choose_spec e).2 _ a)
end
end Caucus

/- CaucusFinite -/
namespace Caucus
open Classical
noncomputable section

def pool {A : Type u} : List A → List (List A)
  | [] => [[]]
  | a::s => let b := pool s; b.map (a :: ·) ++ b

def select {A : Type u} (l : List A) (p : A → Prop) := l.filter fun x => decide (p x)
variable {A : Type u} {x : A} {l : List A} {p : A → Prop}

theorem selected : x ∈ select l p ↔ x ∈ l ∧ p x := by simp [select]

theorem choiceIn (l : List A) (p : A → Prop) : select l p ∈ pool l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    rw [select,List.filter_cons,pool]
    by_cases h : p a
    · simp only [h,decide_true,ite_true]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    simp only [h,decide_false,Bool.false_eq_true,ite_false]
    exact List.mem_append_right _ ih

theorem rep {s : List A} (h : ∀ a ∈ s, a ∈ l) :
    ∃ w ∈ pool l, ∀ a, a ∈ w ↔ a ∈ s := by
  refine ⟨_,choiceIn l (fun x => x ∈ s),?_⟩
  exact fun a => selected.trans ⟨And.right,fun b => ⟨h _ b,b⟩⟩

theorem allRoles (j : Role) : j ∈ roles := by
  rcases j with _ | ⟨(_|_),(_|_)⟩ <;> simp [roles]

theorem startFinite : ∃ l : List Vote, ∀ p, ballot 0 p → p ∈ l := by
  refine ⟨(pool requests).map filed,?_⟩
  intro p h
  rw [ballot] at h
  obtain ⟨w,u,rfl⟩ := h
  obtain ⟨b,c,d⟩ := rep u
  refine List.mem_map.mpr ⟨_,c,?_⟩
  funext s
  simp only [filed,d]

def profileSet (l : List Vote) (t : Profile) := select l (fun f => f t)

def constantOn (l : List Vote) (p : Vote) :=
  ∀ s t, profileSet l s = profileSet l t → (p s ↔ p t)

def charts (l : List Vote) : List Vote :=
  (pool (pool l)).map fun b s => profileSet l s ∈ b

theorem charted {l : List Vote} {p : Vote} (h : constantOn l p) : p ∈ charts l := by
  refine List.mem_map.mpr ⟨_,choiceIn (pool l) (fun w => ∃ t, profileSet l t = w ∧ p t),?_⟩
  funext s
  apply propext
  rw [selected]
  exact ⟨fun ⟨_,t,e,u⟩ => (h t s e).mp u,fun v => ⟨choiceIn _ _,s,rfl,v⟩⟩

theorem full.change {r v s t} (e : ∀ i ∈ v, s i ↔ t i) (h : full r v s) : full r v t := by
  refine ⟨fun x u y a b c => h.1 _ u _ a ((e _ u).mpr b) ((e _ a).mpr c),?_⟩
  intro x c
  obtain ⟨i,b,d,f⟩ := h.2 x c
  exact ⟨i,b,d,(e _ b).mp f⟩

def support (v : Roster) (r : Conflict) (a : Nat → Vote) : Vote :=
  fun t => full r v (fun i => a i t)

theorem constantSupport {l : List Vote} {v r} {a : Nat → Vote} (h : ∀ i ∈ v, a i ∈ l) :
    constantOn l (support v r a) := by
  intro s t e
  have b : ∀ i ∈ v, a i s ↔ a i t := by
    intro i g
    have q : a i ∈ profileSet l s ↔ a i ∈ profileSet l t := by rw [e]
    simpa [profileSet,selected,h i g] using q
  exact ⟨full.change b,full.change fun i u => (b _ u).symm⟩

def survey (u : List Role) (p : Vote) : Vote :=
  fun s => ∀ t, district u s t → p t

theorem finite (k : Nat) : ∃ l : List Vote, ∀ p, ballot k p → p ∈ l := by
  induction k with
  | zero => exact startFinite
  | succ k ih =>
    obtain ⟨l,d⟩ := ih
    refine ⟨(pool roles).flatMap (fun u => (charts l).map (survey u)),?_⟩
    intro p h
    rw [ballot] at h
    obtain ⟨v,r,u,a,_,g,rfl⟩ := h
    obtain ⟨w,c,e⟩ := rep (s:=u) (fun j _ => allRoles j)
    refine List.mem_flatMap.mpr ⟨w,c,List.mem_map.mpr ⟨support v r a,
      charted (constantSupport fun i b => d _ (g i b)),?_⟩⟩
    funext s
    simp only [survey,support,session,district,e]
end
end Caucus

/- CaucusVotes -/
namespace Caucus
open Classical
noncomputable section

def solo : Conflict := fun x y => x = y

theorem singleBallot (s : Committee) : full solo [0] s ↔ s 0 := by
  simp [full,solo]

theorem unchanged {s t : Profile} : district [] s t ↔ s = t :=
  ⟨fun h => funext fun j => h j (by simp),fun e j _ => congrFun e _⟩

theorem self (u : List Role) (s : Profile) : district u s s := fun _ _ => rfl
variable {n m : Nat} {p q : Vote}

theorem ballot.unanimous (h : ballot n p) (u : List Role) : ballot (n+1) (survey u p) := by
  rw [ballot]
  refine ⟨[0],solo,u,fun _ => p,⟨fun _ => rfl,fun _ _ e => Eq.symm e⟩,fun _ _ => h,?_⟩
  funext s
  simp only [session,survey,singleBallot]

theorem ballot.same (h : ballot n p) (e : ∀ s, p s ↔ q s) : ballot n q :=
  (show p = q from funext fun s => propext (e s)) ▸ h

theorem ballot.retain (h : ballot n p) : ballot (n+1) p :=
  (h.unanimous []).same fun s => ⟨fun b => b s (self _ _),fun b _ d => (unchanged.mp d) ▸ b⟩

theorem ballot.later (h : ballot n p) (e : n ≤ m) : ballot m p := by
  induction e with
  | refl => exact h
  | step _ t => exact t.retain

theorem always (n) : ballot n (fun _ => True) := by
  induction n with
  | zero =>
    rw [ballot]
    refine ⟨[],by simp,?_⟩
    funext s
    apply propext
    exact ⟨fun _ => ⟨⟨fun _ => mark 0,fun _ => 0,
      ⟨gift (),gift (),Unit,id,[],fun _ => Unit⟩,
      ⟨gift Unit,gift Unit,Type,id,[],fun _ => Type⟩,
      ⟨gift Type,gift Type,Type 1,id,[],fun _ => Type 1⟩,
      ⟨gift (Type 1),gift (Type 1),Type 2,id,[],fun _ => Type 2⟩⟩,by simp⟩,fun _ => trivial⟩
  | succ _ h => exact h.retain

def rivals : Conflict := fun _ _ => True

theorem veto {v : Roster} {s : Committee} (e : s 0) :
    full rivals (0::v.map Nat.succ) s ↔ ∀ i ∈ v, ¬s (i+1) := by
  constructor
  · intro b i h f
    have y := b.1 0 List.mem_cons_self (i+1) (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i,h,rfl⟩)) e f trivial
    omega
  intro b
  have fixed (x) (h : x ∈ 0::v.map Nat.succ) (u : s x) : x = 0 := by
    rcases List.mem_cons.mp h with f|f
    · exact f
    obtain ⟨i,p,rfl⟩ := List.mem_map.mp f
    exact (b i p u).elim
  exact ⟨fun x h y g d k _ => (fixed x h d).trans (fixed y g k).symm,
    fun _ _ => ⟨0,List.mem_cons_self,trivial,e⟩⟩

theorem review (v : Roster) (w : Nat → Vote) (h : ∀ i ∈ v, ballot n (w i)) :
    ballot (n+1) (fun s => ∀ i ∈ v, ¬ w i s) := by
  let a : Nat → Vote := fun i => match i with
    | 0 => fun _ => True
    | j+1 => w j
  rw [ballot]
  refine ⟨0::v.map Nat.succ,rivals,[],a,⟨fun _ => trivial,fun _ _ _ => trivial⟩,?_,?_⟩
  · intro i b
    rcases List.mem_cons.mp b with rfl|b
    · exact always n
    obtain ⟨j,c,rfl⟩ := List.mem_map.mp b
    exact h j c
  funext s
  apply propext
  constructor
  · intro u t d
    rw [← unchanged.mp d]
    exact (veto (v:=v) (s:=fun i => a i s) trivial).mpr u
  intro u
  exact (veto (s:=fun i => a i s) trivial).mp (u s (self _ _))

theorem ballot.against (h : ballot n p) : ballot (n+1) (fun s => ¬p s) :=
  (review [0] (fun _ => p) (by simp [h])).same fun _ => by simp
end
end Caucus

/- CaucusSize -/
namespace Caucus
open Classical
noncomputable section
attribute [local irreducible] rounds

def turnOut (p : Vote) :=
  if h : ∃ l, electorate p l then (choose h).length else 0

theorem offered : size 0 := by
  have h : 0 < rounds := by rw [rounds]; exact Nat.pow_pos (by decide)
  exact ⟨_,[],(always 0).against.later h,⟨List.nodup_nil,by simp⟩,rfl⟩

theorem achieved : size population ∧ ∀ k, size k → k ≤ population := by
  obtain ⟨b,h⟩ := finite rounds
  let xs := select (b.map turnOut) size
  have inList {k} (g : size k) : k ∈ xs := by
    refine selected.mpr ⟨?_,g⟩
    obtain ⟨p,l,a,e,rfl⟩ := g
    refine List.mem_map.mpr ⟨p,h _ a,?_⟩
    have w : ∃ s, electorate p s := ⟨_,e⟩
    rw [turnOut,dite_eq_left w]
    have t := choose_spec w
    exact (List.perm_ext_iff_of_nodup t.1 e.1 |>.mpr
      fun i => (t.2 i).trans (e.2 i).symm).length_eq
  have u : xs ≠ [] := List.ne_nil_of_mem (inList offered)
  have a : ∃ m, size m ∧ ∀ k, size k → k ≤ m :=
    ⟨xs.max u,(selected.mp (List.max_mem u)).2,fun _ g => List.le_max_of_mem (inList g)⟩
  rw [population,dite_eq_left a]
  exact choose_spec a

theorem interval {p : Vote} {m n : Nat} (b : ballot rounds p)
    (h : ∀ i, i ≤ m → p (delegate i)) (u : ∀ i, p (delegate i) → i ≤ n) :
    m < population := by
  let l := select (List.range (n+1)) (fun i => p (delegate i))
  have e : electorate p l := by
    refine ⟨List.Pairwise.filter _ List.nodup_range,?_⟩
    exact fun i => selected.trans ⟨And.right,fun z => ⟨List.mem_range.mpr (Nat.lt_succ_of_le (u _ z)),z⟩⟩
  have v : List.range (m+1) ⊆ l := fun i w => (e.2 i).mpr (h i (Nat.le_of_lt_succ (List.mem_range.mp w)))
  have t := List.nodup_range.length_le_of_subset v
  rw [List.length_range] at t
  exact Nat.le_trans t (achieved.2 _ ⟨p,l,b,e,rfl⟩)
end
end Caucus

/- CaucusBridge -/
namespace Caucus
open Classical
noncomputable section
open Tickets (Address Pattern)
open Locks (Object)

def path : Object → Dossier
  | .literal k x => code (k,x)
  | .pair u v => bond (path u) (path v)

theorem onto (z : Dossier) : ∃ x, path x = z := by
  obtain ⟨p,h⟩ := z
  induction h with
  | one a => exact ⟨.literal a.1 a.2,rfl⟩
  | two _ _ l r =>
    obtain ⟨u,a⟩ := l
    obtain ⟨v,b⟩ := r
    exact ⟨.pair u v,by rw [path,a,b]; rfl⟩

theorem oneToOne {x y} (e : path x = path y) : x = y := by
  have value (u) : (path x).val u = (path y).val u := congrArg (fun p : Dossier => p.val u) e
  clear e
  induction x generalizing y with
  | literal i v =>
    have t := value []
    cases y <;> simp [path,bond,code,divide,atRoot] at t
    simp [t]
  | pair a b ha hb =>
    cases y with
    | literal => have := value [];simp [path,bond,code,divide,atRoot] at this
    | pair c d =>
      have u : a = c := ha fun s => value (false::s)
      have v : b = d := hb fun s => value (true::s)
      rw [u,v]

def convert (s : Address) := path (Tickets.parse s)

def unfoldPath (p : Dossier) := Tickets.printTree (choose (onto p))

@[simp] theorem inverse (p : Dossier) : convert (unfoldPath p) = p := by
  rw [convert,unfoldPath,Tickets.original,choose_spec (onto p)]

@[simp] theorem restore (s : Address) : unfoldPath (convert s) = s := by
  unfold unfoldPath
  have e := @oneToOne _ (Tickets.parse s) (choose_spec (onto (convert s)))
  rw [e,Tickets.code]

@[simp] theorem joined (s t : Address) :
    convert (Tickets.paste s t) = bond (convert s) (convert t) := by
  have e : Tickets.paste s t =
      Tickets.printTree (.pair (Tickets.parse s) (Tickets.parse t)) := by
    rw [Tickets.printTree,Tickets.code,Tickets.code]
  rw [e,convert,Tickets.original]
  rfl

@[simp] theorem leaf (i x) : convert (Tickets.ink i x) = code (i,x) := by
  change path (Tickets.parse (Tickets.printTree (.literal i x))) = _
  rw [Tickets.original]
  rfl

@[simp] theorem encodeNumber (i) : convert (Tickets.numeral i) = mark i := leaf _ _

@[simp] theorem readNumber (i) : unfoldPath (mark i) = Tickets.numeral i := by
  rw [← encodeNumber,restore]
end
end Caucus

/- CaucusRegister -/
namespace Caucus
open Classical
noncomputable section
open Tickets (Digits Valuation Display)

def readPage.{i} (p : Page.{i}) : Digits.{i} :=
  ⟨p.owner,p.other,p.archive,p.target,p.send,p.keys false,p.keys true⟩

def formOf.{i} (d : Digits.{i}) : Page.{i} :=
  ⟨d.x,d.y,d.output,d.op,d.tail,fun b => if b then d.second else d.first⟩

def project (f : Form) : Valuation :=
  ⟨unfoldPath (f.name false),unfoldPath (f.name true),f.balance false,f.balance true,
    readPage f.a,readPage f.b,readPage f.c,readPage f.d⟩

def complete (v : Valuation) : Form :=
  ⟨fun b => convert (if b then v.r else v.l),fun b => if b then v.n else v.m,
    formOf v.u,formOf v.v,formOf v.w,formOf v.z⟩

theorem realization (v) : project (complete v) = v := by
  simp only [project,complete,Bool.false_eq_true,↓reduceIte,restore]
  rfl

def transcribe (f : Display) : Field := fun z => convert (f (project z))

def contains (a : List Display) (b : List Field) := ∀ f ∈ a, transcribe f ∈ b

theorem contains.add {a b u v} (p : contains a b) (q : contains u v) :
    contains (a++u) (b++v) := by
  intro f h
  rcases List.mem_append.mp h with g|g
  · exact List.mem_append_left _ (p _ g)
  exact List.mem_append_right _ (q _ g)

theorem indexed {A : Type u} (read : A → List Dossier) (k : Form → A) {f : Display}
    {n : Nat} (i : Nat) (h : i < n)
    (e : ∀ z, convert (f (project z)) = ((read (k z))[i]?).getD (mark 0)) :
    transcribe f ∈ lens read n k :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,funext fun z => (e z).symm⟩

theorem numerical :
    contains [Valuation.l,Valuation.r,fun a => Tickets.numeral a.m,fun a => Tickets.numeral a.n,
        fun a => Tickets.numeral (a.m+1),fun a => Tickets.numeral (a.m+a.n),
        fun a => Tickets.numeral (a.m*a.n)]
      (lens account 12 (fun x => x)) := by
  intro f h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact indexed _ _ 0 (by decide) fun z => inverse _
  · exact indexed _ _ 1 (by decide) fun z => inverse _
  · exact indexed _ _ 2 (by decide) fun z => encodeNumber _
  · exact indexed _ _ 3 (by decide) fun z => encodeNumber _
  · exact indexed _ _ 8 (by decide) fun z => encodeNumber _
  · exact indexed _ _ 4 (by decide) fun z => encodeNumber _
  exact indexed _ _ 5 (by decide) fun z => encodeNumber _

theorem official : contains (Tickets.fixed.map (fun a _ => a)) (publicFields.map (fun x _ => x)) := by
  intro f h
  obtain ⟨x,g,rfl⟩ := List.mem_map.mp h
  refine List.mem_map.mpr ⟨convert x,?_,rfl⟩
  simp only [Tickets.fixed,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Tickets.numeral,Tickets.kind0,Tickets.kind1,Tickets.kind2,Tickets.kind3,
      Tickets.glyph0,Tickets.glyph1,Tickets.glyph2,Tickets.glyph3,Tickets.glyph4,leaf]
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
end
end Caucus

/- CaucusLens -/
namespace Caucus
open Classical
noncomputable section
open Tickets (Address Display Digits Valuation Payload values sky)

theorem table.{i} {g : Valuation → Digits.{i}} {k : Form → Page.{i}}
    (e : ∀ z, g (project z) = readPage (k z))
    {u w : Gift.{i} → Address} {t : Type i → Address}
    {r a : Gift.{i} → Dossier} {q : Type i → Dossier}
    (f : ∀ x, convert (u x) = r x) (b : ∀ x, convert (t x) = q x)
    (d : ∀ x, convert (w x) = a x) :
    contains (values g u t w) (lens (printed r q a) 31 k) := by
  intro y h
  simp only [values,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply indexed _ _ 0 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 1 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 18 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 21 (by decide); intro z; rw [e]; exact d _
  · apply indexed _ _ 3 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 20 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 2 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 5 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 4 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 6 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 7 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 10 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 11 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 16 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 14 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 12 (by decide); intro z; rw [e]; exact b _
  · apply indexed _ _ 8 (by decide); intro z; rw [e]; exact f _

theorem upward.{i,j} {g : Valuation → Digits.{i}} {k : Form → Page.{i}}
    (e : ∀ z, g (project z) = readPage (k z))
    {u : Gift.{max i j} → Address} {t : Type (max i j) → Address}
    {r : Gift.{max i j} → Dossier} {q : Type (max i j) → Dossier}
    (f : ∀ x, convert (u x) = r x) (b : ∀ x, convert (t x) = q x) :
    contains (sky.{i,j} g u t) (lens (printHigh.{i,j} r q) 21 k) := by
  intro y h
  simp only [sky,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · apply indexed _ _ 0 (by decide); intro z; rw [e]; exact f _
  · apply indexed _ _ 10 (by decide); intro z; rw [e]; exact b _

theorem inventory : contains Tickets.cards fields := by
  unfold Tickets.cards Tickets.deck0 Tickets.deck1 Tickets.deck2 Tickets.deck3
    fields catalogA catalogB catalogC catalogD
  refine ((((numerical.add official).add ?_).add ?_).add ?_).add ?_
  all_goals
    repeat' apply contains.add
    all_goals
      first
      | exact table (fun _ => rfl) (fun _ => leaf _ _) (fun _ => leaf _ _) (fun _ => leaf _ _)
      | exact upward (fun _ => rfl) (fun _ => leaf _ _) (fun _ => leaf _ _)
end
end Caucus

/- CaucusDesk -/
namespace Caucus
open Classical
noncomputable section
open Tickets (Axis Address Lamp Cell Display doubles starts panel)

def Layout (e : Axis → Role) := ∀ i j, e i = e j → i = j

def shrink (e : Axis → Role) (s : Profile) : Cell := fun i => unfoldPath (s (e i))

def represented (n : Nat) (f : Lamp) :=
  ∀ e, Layout e → ballot n (fun s => f (shrink e s))

theorem nativeField {k : Nat} {f : Field} (h : f ∈ fields) : f ∈ dictionary k := by
  cases k with
  | zero => exact h
  | succ => rw [dictionary.eq_2];exact List.mem_append_left _ h

theorem growIndex {n} {f g : Display} (u : transcribe f ∈ dictionary n)
    (w : transcribe g ∈ dictionary n) :
    transcribe (fun t => Tickets.paste (f t) (g t)) ∈ dictionary (n+1) := by
  rw [dictionary.eq_2]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,u,List.mem_map.mpr ⟨_,w,funext fun _ => (joined _ _).symm⟩⟩)

theorem docket {f} (h : Tickets.enters f) :
    transcribe f ∈ dictionary roles.length := by
  have single (p : Display) (u : p ∈ doubles Tickets.cards) : transcribe p ∈ dictionary 4 := by
    rcases List.mem_append.mp u with a|a
    · exact nativeField (inventory _ a)
    obtain ⟨b,x,d⟩ := List.mem_flatMap.mp a
    obtain ⟨c,y,rfl⟩ := List.mem_map.mp d
    exact growIndex (n:=3) (nativeField (inventory _ x)) (nativeField (inventory _ y))
  rcases List.mem_append.mp h with g|g
  · rcases List.mem_append.mp g with a|a
    · exact nativeField (inventory _ a)
    obtain ⟨b,x,d⟩ := List.mem_flatMap.mp a
    obtain ⟨c,y,rfl⟩ := List.mem_map.mp d
    exact growIndex (n:=4) (nativeField (inventory _ x)) (nativeField (inventory _ y))
  obtain ⟨b,x,d⟩ := List.mem_flatMap.mp g
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp d
  exact growIndex (single _ x) (single _ y)

theorem request (j : Role) {f} (h : Tickets.enters f) : (j,transcribe f) ∈ requests :=
  List.mem_flatMap.mpr ⟨j,allRoles _,List.mem_map.mpr ⟨_,docket h,rfl⟩⟩

theorem original {f} (h : f ∈ Tickets.origins) : represented 0 f := by
  obtain ⟨a,c,p⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp p
  obtain ⟨j,_,p⟩ := List.mem_flatMap.mp p
  obtain ⟨b,d,rfl⟩ := List.mem_map.mp p
  intro e _
  rw [ballot]
  refine ⟨[(e i,transcribe a),(e j,transcribe b)],?_,?_⟩
  · intro t u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl
    · exact request _ c
    exact request _ d
  funext s
  apply propext
  simp only [filed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    transcribe,starts,shrink]
  constructor
  · rintro ⟨x,p,q⟩
    exact ⟨complete x,by rw [realization,← p,inverse],by rw [realization,← q,inverse]⟩
  rintro ⟨x,p,q⟩
  exact ⟨project x,by rw [p,restore],by rw [q,restore]⟩
end
end Caucus

/- CaucusModel -/
namespace Caucus
open Classical
noncomputable section
open Tickets (Axis Lamp Cell masks)
variable {n : Nat} {f : Lamp}

theorem rejection {A : Type u} (l : List A) (F : A → Vote)
    (h : ∀ a ∈ l, ballot n (F a)) : ballot (n+1) (fun s => ∀ a ∈ l, ¬F a s) := by
  let w : Nat → Vote := fun i => if u : i < l.length then F l[i] else fun _ => True
  have e (i) (u : i < l.length) : w i = F l[i] := by simp [w,u]
  have z : ∀ i ∈ List.range l.length, ballot n (w i) := by
    intro i d
    rw [e i (List.mem_range.mp d)]
    exact h _ (List.getElem_mem _)
  apply (review _ _ z).same
  intro s
  constructor
  · intro a x b
    obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp b
    rw [← e i u]
    exact a i (List.mem_range.mpr u)
  intro a i d
  rw [e i (List.mem_range.mp d)]
  exact a _ (List.getElem_mem _)

theorem dark {l : List Lamp} (h : ∀ f ∈ l, represented n f) :
    represented (n+1) (Tickets.dark l) :=
  fun e a => rejection l (fun f s => f (shrink e s)) (fun f u => h f u e a)

theorem represented.openOne (h : represented n f) (i : Axis) :
    represented (n+2) (Tickets.along i f) := by
  intro e a
  apply ((h e a).against.unanimous [e i]).same
  intro s
  constructor
  · intro u c b
    let t : Profile := fun j => if j = e i then convert (c i) else s j
    have z : district [e i] s t := by
      intro j d
      simp [t,show j ≠ e i by simpa using d]
    have r : shrink e t = c := by
      funext j
      by_cases w : j = i
      · subst j; simp [shrink,t]
      have y : e j ≠ e i := fun q => w (a _ _ q)
      simpa [shrink,t,y] using (b j w).symm
    exact r ▸ u t z
  intro u t d
  apply u (shrink e t)
  intro j w
  have y : e j ≠ e i := fun q => w (a _ _ q)
  rw [shrink,shrink,← d _ (by simp [y])]

theorem masked {l b : List Lamp} (h : b ∈ masks l) : b ⊆ l := by
  induction l generalizing b with
  | nil =>
    have : b = [] := by simpa [masks] using h
    rw [this]
    exact List.Subset.refl _
  | cons a l ih =>
    rw [masks] at h
    rcases List.mem_append.mp h with u|u
    · exact fun _ w => List.mem_cons_of_mem _ (ih u w)
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp u
    intro x w
    rcases List.mem_cons.mp w with rfl|b
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih m b)

theorem simulation (h : Tickets.lit f n) : represented (2*n) f := by
  induction n generalizing f with
  | zero => exact original h
  | succ n ih =>
    rw [Nat.mul_succ]
    rw [Tickets.lit,Tickets.layers,Tickets.wire] at h
    rcases List.mem_append.mp h with u|u
    · rcases List.mem_append.mp u with a|a
      · exact fun e d => (ih a e d).retain.retain
      obtain ⟨l,b,rfl⟩ := List.mem_map.mp a
      exact fun e d => (dark (n:=2*n) (fun _ w => ih (masked b w)) e d).retain
    obtain ⟨i,_,a⟩ := List.mem_flatMap.mp u
    obtain ⟨g,w,rfl⟩ := List.mem_map.mp a
    exact (ih w).openOne i
end
end Caucus

/- CaucusProfiles -/
namespace Caucus
open Classical
noncomputable section
open Tickets (Axis Cell)
open Tickets.Axis

def group : Axis → Role
  | north => some (false,false)
  | east => some (false,true)
  | south => some (true,false)
  | west => some (true,true)

def window : Axis → Role
  | north => none
  | east => group north
  | south => group east
  | west => group south

theorem groupLayout : Layout group := by
  intro i j
  cases i <;> cases j <;> simp [group]

theorem windowLayout : Layout window := by
  intro i j
  cases i <;> cases j <;> simp [window,group]

def free := Tickets.axes.map group

def equal (t : Profile) := ∃ j, ∀ a, t (group a) = mark j

def blank (n : Nat) : Form :=
  {complete Tickets.blank with balance := fun _ => n}

theorem sameNumber : ballot 0 equal := by
  let f : Field := fun z => mark (z.balance false)
  have reg : f ∈ fields := by
    have g : transcribe (fun v => Tickets.numeral v.m) ∈ fields := by
      apply inventory
      unfold Tickets.cards Tickets.initial
      repeat' first | apply List.mem_append_left
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have e : transcribe (fun v => Tickets.numeral v.m) = f := funext fun _ => encodeNumber _
    exact e ▸ g
  rw [ballot]
  refine ⟨Tickets.axes.map fun i => (group i,f),?_,?_⟩
  · intro x b
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
    exact List.mem_flatMap.mpr ⟨group i,allRoles _,List.mem_map.mpr ⟨_,nativeField reg,rfl⟩⟩
  funext t
  apply propext
  constructor
  · rintro ⟨j,h⟩
    refine ⟨blank j,?_⟩
    intro x u
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    exact h i
  rintro ⟨z,p⟩
  exact ⟨_,fun i => p _ (List.mem_map.mpr ⟨i,Tickets.axis i,rfl⟩)⟩

theorem fixed {s t} (h : district free s t) : s none = t none :=
  h none (by simp [free,Tickets.axes,group])

def meeting (i j : Nat) : Profile := fun k => if k = none then mark i else mark j

theorem visit (i j) : district free (delegate i) (meeting i j) ∧
    ∀ a, meeting i j (group a) = mark j := by
  constructor
  · intro k h
    rcases k with _ | ⟨(_|_),(_|_)⟩ <;> simp_all [free,Tickets.axes,group,delegate,meeting]
  intro a
  cases a <;> rfl

theorem sameCell {t : Profile} {j : Nat} (w : ∀ a, t (group a) = mark j) :
    shrink group t = Tickets.start j := by
  funext i
  rw [shrink,w,readNumber]
  rfl
end
end Caucus

/- CaucusHouse -/
namespace Caucus
open Classical
noncomputable section
open Tickets.Axis
open Bindery (file)
open Tickets (read height)
attribute [local irreducible] rounds Tickets.height Bindery.depth Locks.budget

theorem fieldCount : fields.length = 363 := by
  simp only [fields,catalogA,catalogB,catalogC,catalogD,publicFields,lens,List.length_map,
    List.length_append,List.length_range,List.length_cons,List.length_nil]

theorem sizePower {k m : Nat} (h : 2*k+4 ≤ m) : 2*4^k+4 ≤ 2^m := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [Nat.pow_add,Nat.pow_mul] at a
  change 4^k*16 ≤ 2^m at a
  have b : 0 < 4^k := Nat.pow_pos (by decide)
  omega

theorem room : 2*height+4 ≤ rounds := by
  rw [rounds,fieldCount,Tickets.height,Tickets.cardsSize]
  apply sizePower
  decide

def affirm (g : Locks.Gate) (s : Profile) :=
  ∃ i j, read (unfoldPath (s none)) = file i ∧
    read (unfoldPath (s (group north))) = file j ∧ g i j

theorem matching {g} (h : Spectrum.binary g) : ballot (2*height) (affirm g) := by
  have q := Tickets.express (Bindery.lookup h .a .b) Tickets.outer Tickets.arrangement
  have b : 3*(2*Locks.budget+2)+4 ≤ height := by
    have a := Bindery.room
    have z := Tickets.space
    unfold Tickets.work at z
    omega
  exact simulation (q.raise b) window windowLayout

theorem result {t : Profile} {g : Locks.Gate} {i j : Nat}
    (a : t none = mark i) (b : ∀ x, t (group x) = mark j) :
    affirm g t ↔ g i j := by
  unfold affirm
  rw [a,b,readNumber,readNumber,Tickets.readNumber,Tickets.readNumber]
  constructor
  · rintro ⟨u,v,e,k,h⟩
    rw [Bindery.fileOne e,Bindery.fileOne k]
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem ballot.rule {n} {p q r : Vote}
    (a : ballot n p) (b : ballot n q) (c : ballot n r) :
    ballot (n+3) (fun s => p s → q s → r s) := by
  have v : ∀ x ∈ [(fun t => ¬p t),(fun t => ¬q t),r], ballot (n+1) x := by
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact a.against
    · exact b.against
    exact c.retain
  have z := rejection _ (fun f : Vote => f) v
  exact z.against.same fun _ => by simp
end
end Caucus

/- CaucusTransfer -/
namespace Caucus
open Classical
noncomputable section
open Tickets (Beacon Lamp schedule height start)
attribute [local irreducible] rounds Tickets.height Tickets.schedule Tickets.supply

theorem quorum {g f} (b : Spectrum.binary g) (h : f ∈ schedule) :
    ∃ p, ballot rounds p ∧ ∀ i, p (delegate i) ↔ ∀ j, f j → g i j := by
  rw [Tickets.schedule] at h
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp h
  have u : ballot (2*height) (fun s => x (shrink group s)) :=
    simulation (n:=height) a group groupLayout
  have z := (ballot.rule (sameNumber.later (Nat.zero_le _)) u (matching b)).unanimous free
  refine ⟨_,z.later room,?_⟩
  intro i
  constructor
  · intro p j e
    obtain ⟨d,y⟩ := visit i j
    exact (result (t:=meeting i j) rfl y).mp
      (p _ d ⟨j,y⟩ (by rw [sameCell y];exact e))
  rintro p t d ⟨j,y⟩ e
  rw [sameCell y] at e
  exact (result (i:=i) (fixed d).symm y).mpr (p j e)

theorem reach {g m} (b : Spectrum.binary g)
    (l : ∀ i, i ≤ m → ∀ j, Tickets.supply schedule ≤ j → g i j)
    (v : ∃ k, ∀ i, g i (Tickets.supply schedule) → i ≤ k) :
    m < population := by
  have pos : 0 < Tickets.supply schedule := by
    obtain ⟨_,_,a⟩ := TreeColors.ninetyNinthTime
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) a
  obtain ⟨f,h,a,c⟩ := Tickets.longest pos
  obtain ⟨p,d,t⟩ := quorum b h
  obtain ⟨k,w⟩ := v
  exact interval d (fun i u => (t _).mpr fun j q => l i u j (c j q))
    (fun i u => w i ((t _).mp u _ a))
end
end Caucus

/- CrescendoDepth -/
namespace Crescendo
open Classical
noncomputable section
open Substitution (Shift cross)
open Strata (ring)

def variations : Nat → Shift → Shift
  | 0 => ring
  | n+1 => cross (variations n)

def part (n : Nat) :=
  variations n Spectrum.chorus (Spectrum.chorus Cadence.sweep) Cadence.flight

def tune (p : Nat → Nat) (x : Nat) := part (p x) p x

def height (p : Nat → Nat) (x : Nat) := p (tune (Substitution.liftAt p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p (2^j+1)

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ i ≤ limit (2^j+1) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Crescendo

/- HarmonicsCrescendo -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.cr_variations {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) e (fun _ _ => @Crescendo.variations) 1650 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h6 := Form.num.map (h4.map h4)
    let h7 := e.with h6
    let h8 := h6.here e
    let h14 := h8.under Form.num
    let h15 := Form.num.here h7
    let h22 := Form.num.every ((h14.ap (h15.succ)).test ((Gate.su_cross (h7.with Form.num)).ap (h14.ap h15)))
    refine h6.solve (((h8.ap (Gate.nat 0 h7)).test (Gate.st_ring h7)).and h22) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Crescendo.variations.eq_2,b,← h]
    rintro rfl
    exact ⟨Crescendo.variations.eq_1,Crescendo.variations.eq_2⟩
  decide

theorem Gate.cr_part {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Crescendo.part) 1870 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h5 := Gate.sp_chorus h1
    let h10 := Gate.cad_flight h1
    let h11 := ((((Gate.cr_variations h1).ap (Form.num.here e)).ap h5).ap (h5.ap (Gate.cad_sweep h1))).ap h10
    let h12 := Form.num.map Form.num
    exact (Form.num.abstract (h12.map h12) h11)
  decide

theorem Gate.cr_tune {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Crescendo.tune) 2030 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h7 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.cr_part (h2.with Form.num)).ap (h6.ap h7)).ap h6).ap h7)
    exact (h1.abstract h1 h12)
  decide

theorem Gate.cr_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Crescendo.height) 2190 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.cr_tune h3).ap ((Gate.su_liftAt h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.cr_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Crescendo.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h23 := Gate.nat 1 h4
    let h24 := ((Gate.l_add h4).ap (((Gate.l_pow h4).ap (Gate.nat 2 h4)).ap ((Form.num.here h1).under h3))).ap h23
    let h25 := ((Gate.cr_height h4).ap h6).ap h24
    let h26 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h25
    let h30 := Form.num.map Form.truth
    exact (Form.num.abstract h30 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h26))))
  decide
end
end Harmonics

/- CrescendoGrowth -/
namespace Crescendo
open Classical
noncomputable section
open Strata Chime TreeColors Spectrum

theorem authorized : Spectrum.binary (fun i j => i ≤ limit (2^j+1)) :=
  fromBox condition (Harmonics.Gate.cr_condition Harmonics.desk Harmonics.Form.num) _ answers

theorem each (n : Nat) : Substitution.enlarges (variations n) := by
  induction n with
  | zero => exact Substitution.ground
  | succ _ g => exact g.next

theorem stage (n : Nat) : rising (part n) :=
  (((each n).again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem transport (n : Nat) : lifts (part n) :=
  (((each n).again Strata.base).again diagonal.more).carry Cadence.takesOff Cadence.carries
variable {p : Rate} {x n m : Nat}

theorem leap (n) (t : fast p) (h : 256 ≤ x) : 2*part n p x < part (n+1) p x :=
  (each n).higher Strata.base diagonal.more Cadence.takesOff t h (n:=1) (by have := t x h;omega)

theorem ordered (t : fast p) (h : 256 ≤ x) (a : n ≤ m) : part n p x ≤ part m p x := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih <| Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_of_lt (leap k t h))

theorem swift : rising tune := fun p t x h => stage (p x) p t x h

theorem lift : lifts tune := fun p q s t a x y h b =>
  Nat.le_trans (transport _ p q s t a x y h b) (ordered t (Nat.le_trans h b) (a x y h b))

theorem measure : Spectrum.pays (tune (ArrowRows.step (Summit.count Summit.rank99))) limit :=
  Substitution.measure.raise lift swift
attribute [local irreducible] Tickets.supply Tickets.schedule Caucus.population ninetyNinthEntry

theorem book {n j a : Nat} (u : a = 2^n+1) (h : n ≤ j) : a ≤ 2^j+1 :=
  u.symm ▸ Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) 1

theorem bump {u i n : Nat} (a : i ≤ u+1) (b : u < n) : i ≤ n := Nat.le_trans a b

theorem enrolled {x} (w : ArrowRows.fits x ninetyNinthEntry) :
    2^(ArrowRows.step (Summit.count (tune (ArrowRows.step (Summit.count Summit.rank99)))) x)
      + 1 < Caucus.population := by
  apply Caucus.reach authorized
  · intro i u j b
    have v := book ninetyNinthReader b
    exact bump u (measure ⟨w.1,Nat.le_trans w.2 v⟩)
  exact ⟨_,fun _ d => d⟩
end
end Crescendo

/- CrescendoVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

theorem hundredthUpper {v r l} (g : Caucus.graph r) (h : Caucus.family r v l) :
    l.length^3 ≤ 3^v.length :=
  Caucus.upper v g h

theorem hundredthExact (n) : Caucus.maximum (3*n) = 3^n := Caucus.exactMaximum n

theorem hundredthFinite (k) : ∃ l : List Caucus.Vote, ∀ p, Caucus.ballot k p → p ∈ l :=
  Caucus.finite k

theorem hundredthAttained :
    Caucus.size Caucus.population ∧ ∀ k, Caucus.size k → k ≤ Caucus.population :=
  Caucus.achieved

theorem hundredthFields : Caucus.fields.length = 363 := Caucus.fieldCount

theorem hundredthTranslation {n f} (h : Tickets.lit f n) : Caucus.represented (2*n) f :=
  Caucus.simulation h

theorem hundredthCommittees : hundredthEntry = 3^Caucus.population := hundredthExact _
attribute [local irreducible] Caucus.rounds Caucus.population ninetyNinthEntry hundredthEntry
namespace Summit

def rank100 := Crescendo.tune (step (count rank99))

theorem voters100 {x} (w : fits x ninetyNinthEntry) :
    2^(step (count rank100) x) + 1 < Caucus.population := Crescendo.enrolled w

theorem voterBound {a m d : Nat} (h : a = 3^m) (u : d+1 < m) : 3^(d+1) < a := by
  rw [h]
  exact Nat.pow_lt_pow_right (by decide) u

theorem tally100 {x} (w : fits x ninetyNinthEntry) :
    3^(2^(step (count rank100) x) + 1) < hundredthEntry :=
  voterBound hundredthCommittees (voters100 w)

theorem countUnder (d : Nat) : d < 3^(d+1) :=
  Nat.lt_of_le_of_lt (Nat.le_succ d) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) _))

theorem measured100 {x} (w : fits x ninetyNinthEntry) :
    2^(step (count rank100) x) < hundredthEntry :=
  Nat.lt_trans (countUnder _) (tally100 w)

theorem transfer100 {x} (w : fits x ninetyNinthEntry) :
    fits (step (count rank100) x) hundredthEntry ∧
    step (count rank100) x < hundredthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured100 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank100 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem hundredthJump :
    repeatOp unit (Summit.count Summit.rank100 ninetyNinthEntry) ninetyNinthEntry < hundredthEntry :=
  (Summit.transfer100 ⟨ninetyNinthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredthWins : ninetyNinthEntry < hundredthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyNinthLarge))
    (Fresh.single ninetyNinthLarge PlotScale.hundredthJump)

theorem hundredthLarge : 256 ≤ hundredthEntry :=
  Nat.le_trans ninetyNinthLarge (Nat.le_of_lt hundredthWins)
end
end TreeColors

/- ParityMatrix -/
namespace Parity
open Classical
noncomputable section

abbrev Row := Nat → Bool

abbrev Space := Row → Prop

abbrev Strip := Row → Bool

abbrev Tile := Strip × Strip

def apart (x y : Row) := ∀ i, x i = true → y i = false

def paint (x y : Row) : List Tile → Bool
  | [] => false
  | a::l => (a.1 x && a.2 y) ^^ paint x y l

def correct (W : Space) (l : List Tile) :=
  ∀ x, W x → ∀ y, W y → paint x y l = decide (apart x y)

def rank (W : Space) :=
  if h : ∃ t, correct W t ∧ ∀ u, correct W u → t.length ≤ u.length
  then (choose h).length else 0

def zero : Row := fun _ => false

def plus (f g : Row) : Row := fun i => f i ^^ g i

def shift (f : Row) : Row := fun i => f (i+1)

def short (n : Nat) (f : Row) := ∀ i, n ≤ i → f i = false

inductive span (B : Space) : Row → Prop where
  | silent : span B zero
  | take {x : Row} (h : B x) (finite : ∃ n, short n x) : span B x
  | mix {x y : Row} : span B x → span B y → span B (plus x y)
  | down {x : Row} : span B x → span B (shift x)
end
end Parity

/- ParityKeys -/
namespace Parity
open Classical
noncomputable section

abbrev Data.{i} := (A : Type i) × A

abbrev Sign := Nat × Data.{4}

abbrev Action := (A : Type 5) → (Sign → A) → (A → A → A) → A

def uniform (x : Action) :=
  ∀ (A B : Type 5) (a : Sign → A) (b : Sign → B)
    (p : A → A → A) (q : B → B → B) (f : A → B),
    (∀ t, f (a t) = b t) → (∀ u v, f (p u v) = q (f u) (f v)) →
    f (x A a p) = x B b q

abbrev Key := {x // uniform x}

def symbol (t : Sign) : Key :=
  ⟨fun _ a _ => a t,fun _ _ _ _ _ _ _ e _ => e t⟩

def fuse (x y : Key) : Key :=
  ⟨fun A a p => p (x.val A a p) (y.val A a p),by
    intro A B a b p q f u v
    rw [v,x.property A B a b p q f u v,y.property A B a b p q f u v]⟩

abbrev box.{i} {A : Type i} (x : A) : Data.{i} := ⟨A,x⟩

def tag (k : Nat) (d : Data.{4}) : Key := symbol (k,d)

def t0 (v : Data.{0}) := tag 0 (box (ULift.up.{4} v))

def t1 (v : Data.{1}) := tag 1 (box (ULift.up.{4} v))

def t2 (v : Data.{2}) := tag 2 (box (ULift.up.{4} v))

def t3 (v : Data.{3}) := tag 3 (box (ULift.up.{4} v))

def t4 {A : Type 4} (x : A) := tag 4 (box x)

def natKey (i : Nat) := t0 (box i)
end
end Parity

/- ParitySamples -/
namespace Parity
open Classical
noncomputable section

structure Channel.{i} where
  src : Type i
  dst : Type i
  atNow : src
  earlier : List src
  arrow : src → dst
  extra : Type i

abbrev Stereo.{i} := Bool → Channel.{i}

structure Sample where
  key : Bool → Key
  count : Bool → Nat
  u : Stereo.{0}
  v : Stereo.{1}
  w : Stereo.{2}
  z : Stereo.{3}

abbrev Probe := Sample → Key

def readout.{i} (x y : Channel.{i}) : List Data.{i} :=
  [box x.atNow,box (x.arrow x.atNow),box x.arrow,box (fun _ : x.src => x.atNow),
   box x.earlier,box (x.atNow :: x.earlier),box ([] : List x.extra),
   box (x.atNow,y.atNow),box (x.arrow x.atNow,y.atNow)]

def diagram.{i} (x y : Channel.{i}) : List (Type i) :=
  [x.src,x.dst,x.extra,List x.extra,x.extra × y.extra,x.extra → y.extra,x.src → y.dst]

def vectors.{i} (a : Stereo.{i}) :=
  readout (a false) (a true) ++ readout (a true) (a false)

def scalars.{i} (a : Stereo.{i}) :=
  diagram (a false) (a true) ++ diagram (a true) (a false)

def observations.{i} (f : Data.{i} → Key) (g : Type i → Key) (d : Data.{i} → Key)
    (a : Stereo.{i}) : List Key :=
  (vectors a).map f ++ (vectors a).map d ++ (scalars a).map g

def raised.{i,j} (f : Data.{max i j} → Key) (g : Type (max i j) → Key)
    (a : Stereo.{i}) : List Key :=
  (scalars a).map (fun b => g (ULift.{j} b)) ++
  (vectors a).map (fun x => f (box (ULift.up.{j} x.2)))

def ty0 (A : Type) := t1 (box A)

def ty1 (A : Type 1) := t2 (box A)

def ty2 (A : Type 2) := t3 (box A)

def ty3 (A : Type 3) := t4 A

def basis (s : Sample) : List Key :=
  let x := s.count false
  let y := s.count true
  [s.key false,s.key true] ++ [0,1,x,y,x+1,y+1,x+y,x*y,x-y,y-x,x^y,y^x,x/y,y/x,x%y,y%x].map natKey ++
  [t0 (box ()),t0 (box false),t0 (box true),t0 (box False),t0 (box True),
   ty0 Unit,ty0 Nat,ty0 Bool,ty0 Prop,ty0 Int,ty1 Type,ty2 (Type 1),ty3 (Type 2),
   ty1 Data.{0},ty2 Data.{1},ty3 Data.{2}]

def probes {A : Type u} (read : A → List Key) (n : Nat) (k : Sample → A) :=
  (List.range n).map fun i s => ((read (k s))[i]?).getD (natKey 0)

def instruments :=
  probes basis 34 (fun s => s) ++
  probes (observations t0 ty0 (fun x => t1 (box x))) 50 Sample.u ++
  probes (observations t1 ty1 (fun x => t2 (box x))) 50 Sample.v ++
  probes (observations t2 ty2 (fun x => t3 (box x))) 50 Sample.w ++
  probes (observations t3 ty3 t4) 50 Sample.z ++
  probes (raised.{0,0} t0 ty0) 32 Sample.u ++
  probes (raised.{0,1} t1 ty1) 32 Sample.u ++
  probes (raised.{1,1} t1 ty1) 32 Sample.v ++
  probes (raised.{0,2} t2 ty2) 32 Sample.u ++
  probes (raised.{1,2} t2 ty2) 32 Sample.v ++
  probes (raised.{2,2} t2 ty2) 32 Sample.w ++
  probes (raised.{0,3} t3 ty3) 32 Sample.u ++
  probes (raised.{1,3} t3 ty3) 32 Sample.v ++
  probes (raised.{2,3} t3 ty3) 32 Sample.w ++
  probes (raised.{3,3} t3 ty3) 32 Sample.z
end
end Parity

/- ParityRing -/
namespace Parity
open Classical
noncomputable section

abbrev Port := Fin 17

abbrev Point := (Port → Key) × Sample

abbrev Tensor := Point → Prop

abbrev Family := Tensor → Prop

def matchSample (a : Port) (f : Probe) : Tensor := fun s => s.1 a = f s.2

def agree (a b : Port) : Tensor := fun s => s.1 a = s.1 b

def joined (a b c : Port) : Tensor := fun s => s.1 a = fuse (s.1 b) (s.1 c)

def elementary (p : Tensor) :=
  (∃ a f, f ∈ instruments ∧ p = matchSample a f) ∨
  (∃ a b, p = agree a b) ∨ (∃ a b c, p = joined a b c)

inductive ring (F : Family) : Family where
  | one : ring F (fun _ => True)
  | atom {f} : F f → ring F f
  | add {f g} : ring F f → ring F g → ring F (fun s => f s ≠ g s)
  | mul {f g} : ring F f → ring F g → ring F (fun s => f s ∧ g s)

def parallel (axes : List Port) (vary : Bool) (s t : Point) :=
  (∀ i, i ∉ axes → s.1 i = t.1 i) ∧ (vary = false → s.2 = t.2)

def shadow (axes : List Port) (vary : Bool) (f : Tensor) : Tensor :=
  fun s => ∃ t, parallel axes vary s t ∧ f t

def pool : Nat → Family
  | 0 => ring elementary
  | n+1 => ring fun p => ∃ a b f, pool n f ∧ p = shadow a b f

/-- One projection round per Boolean function of 17 bits. -/
def depth := 2^(2^17)

def trace (f : Tensor) : Row :=
  fun i => decide (∃ z, f (fun _ => natKey i,z))

def bank (x : Row) := ∃ f, pool depth f ∧ x = trace f

def total := rank (span bank)
end
end Parity

/- ColorRectangles -/
namespace TreeColors

noncomputable def hundredFirstEntry := Parity.total
end TreeColors

/- ParityPivot -/
namespace Parity
open Classical
noncomputable section

def change (k : Strip) (u : Row) (a : Tile) : Tile :=
  (fun x => a.1 x ^^ (k x && a.1 u),a.2)

theorem combine (a b c d e : Bool) :
    (((a ^^ (b && c)) && d) ^^ e) = (((a && d) ^^ (b && (c && d))) ^^ e) := by
  rw [Bool.and_xor_distrib_right,Bool.and_assoc]

theorem mixRow (k : Strip) (u : Row) (l : List Tile) (x y : Row) :
    paint x y (l.map (change k u)) = (paint x y l ^^ (k x && paint u y l)) := by
  induction l with
  | nil => simp [paint]
  | cons a l ih =>
    rw [List.map_cons,paint,ih,paint,paint,change,combine,Bool.and_xor_distrib_left]
    simp only [Bool.xor_assoc]
    rw [← Bool.xor_assoc (k x && _),Bool.xor_comm (k x && _),Bool.xor_assoc]

theorem pivot {l : List Tile} {u v : Row} (h : paint u v l = true) :
    ∃ k : Strip, ∃ w : List Tile, w.length + 1 = l.length ∧
      ∀ x y, paint x y w = (paint x y l ^^ (k x && paint u y l)) := by
  induction l with
  | nil => simp [paint] at h
  | cons a l ih =>
    cases c : a.1 u with
    | false =>
      have q : paint u v l = true := by simpa [paint,c] using h
      obtain ⟨k,w,g,f⟩ := ih q
      refine ⟨k,a::w,by simp [g],?_⟩
      intro x y
      simp only [paint,c,f,Bool.false_and,Bool.false_xor,Bool.xor_assoc]
    | true =>
      refine ⟨a.1,l.map (change a.1 u),by simp,?_⟩
      intro x y
      rw [← mixRow]
      simp only [List.map_cons,paint,change,c,Bool.and_true,Bool.xor_self,Bool.false_and,
        Bool.false_xor]

abbrev Pair := Row × Row

def stairs (s : List Pair) (l : List Tile) :=
  (∀ a ∈ s, paint a.1 a.2 l = true) ∧
  s.Pairwise (fun a b => paint a.1 b.2 l = false)

theorem independent {s l} (h : stairs s l) : s.length ≤ l.length := by
  induction s generalizing l with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨k,w,b,d⟩ := pivot (h.1 a List.mem_cons_self)
    have off (t) (v : t ∈ s) (x) : paint x t.2 w = paint x t.2 l := by
      rw [d,(List.pairwise_cons.mp h.2).1 t v]
      simp
    have z : stairs s w := by
      constructor
      · intro t v
        rw [off _ v]
        exact h.1 _ (List.mem_cons_of_mem _ v)
      exact (List.pairwise_cons.mp h.2).2.imp_of_mem
        fun _ v u => (off _ v _).trans u
    rw [List.length_cons,← b]
    exact Nat.succ_le_succ (ih z)
end
end Parity

/- ParityBasis -/
namespace Parity
open Classical
noncomputable section

def put (b : Bool) (x : Row) : Row
  | 0 => b
  | i+1 => x i

def extend (b : Bool) (p : Pair) : Pair := (put b p.1,put (!b) p.2)

def chain : Nat → List Pair
  | 0 => [(zero,zero)]
  | n+1 => (chain n).map (extend true) ++ (chain n).map (extend false)

theorem chainCount (n) : (chain n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [chain,List.length_append,List.length_map,List.length_map,h,Nat.pow_succ]
    omega
variable {x y : Row} {b : Bool} {n : Nat} {p : Pair}

theorem brief : short (n+1) (put b x) ↔ short n x := by
  refine ⟨fun h i d => h (i+1) (Nat.succ_le_succ d),?_⟩
  intro h i v
  cases i with
  | zero => omega
  | succ j => exact h j (Nat.le_of_succ_le_succ v)

theorem separate : apart (put b x) (put (!b) y) ↔ apart x y := by
  refine ⟨fun h i => h (i+1),?_⟩
  intro h i
  cases i with
  | zero => simp [put]
  | succ j => exact h j

theorem validPair (a : p ∈ chain n) : short n p.1 ∧ short n p.2 ∧ apart p.1 p.2 := by
  induction n generalizing p with
  | zero =>
    have u : p = (zero,zero) := by simpa [chain] using a
    simp [u,short,zero,apart]
  | succ n ih =>
    rw [chain] at a
    rcases List.mem_append.mp a with w|w <;>
      obtain ⟨q,u,rfl⟩ := List.mem_map.mp w <;>
      simpa only [extend,brief,separate] using ih u

theorem order (n) : (chain n).Pairwise (fun a b => ¬apart a.1 b.2) := by
  induction n with
  | zero => simp [chain]
  | succ n h =>
    rw [chain]
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · exact h.imp fun p w => p (separate.mp w)
    · exact h.imp fun p w => p (separate.mp w)
    intro p a q b h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact Bool.false_ne_true (h 0 rfl).symm

theorem lower {l} (h : correct (short n) l) : 2^n ≤ l.length := by
  rw [← chainCount]
  apply independent
  constructor
  · intro a u
    obtain ⟨p,q,t⟩ := validPair u
    rw [h _ p _ q,decide_eq_true t]
  apply (order n).imp_of_mem
  intro x y u v b
  rw [h _ (validPair u).1 _ (validPair v).2.1,decide_eq_false b]
end
end Parity

/- ParityRank -/
namespace Parity
open Classical
noncomputable section

abbrev allRows (n) := (chain n).map Prod.fst

theorem noRepeat (n) : (allRows n).Nodup := by
  unfold allRows List.Nodup
  rw [List.pairwise_map]
  apply (order n).imp_of_mem
  intro x y _ v b e
  apply b
  change x.1 = y.1 at e
  rw [e]
  exact (validPair v).2.2

theorem present {n x} (h : short n x) : x ∈ allRows n := by
  induction n generalizing x with
  | zero =>
    have e : x = zero := funext fun i => h _ (Nat.zero_le i)
    simp [allRows,e,chain]
  | succ n ih =>
    have z : short n (shift x) := fun i v => h _ (Nat.succ_le_succ v)
    obtain ⟨p,d,e⟩ := List.mem_map.mp (ih z)
    have t : extend (x 0) p ∈ chain (n+1) := by
      rw [chain]
      cases x 0
      · exact List.mem_append_right _ (List.mem_map_of_mem d)
      · exact List.mem_append_left _ (List.mem_map_of_mem d)
    exact List.mem_map.mpr ⟨_,t,by simp only [extend,e];funext i;cases i <;> rfl⟩

def line (z : Row) : Tile := (fun x => decide (x = z),fun y => decide (apart z y))

theorem display (l : List Row) (h : l.Nodup) (x y) :
    paint x y (l.map line) = decide (x ∈ l ∧ apart x y) := by
  induction l with
  | nil => simp [paint]
  | cons z l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    by_cases e : x = z
    · subst x
      simp [paint,line,ih b,a]
    simp [paint,line,ih b,e]

theorem fullBoard (n : Nat) : correct (short n) ((allRows n).map line) := by
  intro x h y _
  rw [display _ (noRepeat n)]
  simp [present h]

theorem dimension (n : Nat) : rank (short n) = 2^n := by
  let l := (allRows n).map line
  have v : l.length = 2^n := by simp [l,chainCount]
  have w : ∃ t, correct (short n) t ∧ ∀ u, correct (short n) u → t.length ≤ u.length :=
    ⟨l,fullBoard n,fun u h => Nat.le_trans (Nat.le_of_eq v) (lower h)⟩
  rw [rank,dite_eq_left w]
  exact Nat.le_antisymm (Nat.le_trans ((choose_spec w).2 l (fullBoard n)) (Nat.le_of_eq v))
    (lower (choose_spec w).1)
end
end Parity

/- ParitySpan -/
namespace Parity
open Classical
noncomputable section

def bound (B : Space) (n : Nat) := ∀ x, B x → (∃ m, short m x) → short n x

def width (B : Space) :=
  if h : ∃ n, bound B n ∧ ∀ m, bound B m → n ≤ m then choose h else 0
variable {B : Space} {x : Row} {n : Nat}

theorem short.up (a : short n x) {m} (e : n ≤ m) : short m x :=
  fun _ b => a _ (Nat.le_trans e b)

theorem short.close (a : short (n+1) x) (p : x n = false) : short n x := by
  intro i w
  rcases Nat.eq_or_lt_of_le w with rfl|b
  · exact p
  exact a i b

theorem boundedSpan (h : bound B n) (a : span B x) : short n x := by
  induction a with
  | silent => exact fun _ _ => rfl
  | take g p => exact h _ g p
  | mix _ _ y z => exact fun i w => by rw [plus,y i w,z i w];rfl
  | down _ z => exact fun i w => z _ (Nat.le_succ_of_le w)

theorem span.nil (h : short 0 x) : span B x :=
  (show x = zero from funext fun i => h i (Nat.zero_le _)).symm ▸ span.silent

theorem extendSpan (a : span B x) (m : short (n+1) x) (c : x n = true)
    (h : ∀ y, short n y → span B y) : ∀ y, short (n+1) y → span B y := by
  intro y t
  cases d : y n with
  | false => exact h y (t.close d)
  | true =>
    have r : short (n+1) (plus y x) := fun i b => by rw [plus,t i b,m i b];rfl
    have z := h _ (r.close (by rw [plus,d,c];rfl))
    have u : plus (plus y x) x = y := by
      funext i
      simp [plus]
    rw [← u]
    exact z.mix a

theorem complete (a : span B x) (m : short (n+1) x) (c : x n = true) :
    ∀ y, short (n+1) y → span B y := by
  induction n generalizing x with
  | zero => exact extendSpan a m c (fun _ h => span.nil h)
  | succ n ih =>
    exact extendSpan a m c (ih a.down (fun _ h => m _ (Nat.succ_le_succ h)) c)

theorem attained (h : ∃ n, bound B n) : bound B (width B) ∧ ∀ m, bound B m → width B ≤ m := by
  obtain ⟨n,b⟩ := h
  have w : ∃ n, bound B n ∧ ∀ m, bound B m → n ≤ m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases z : ∃ m, m < n ∧ bound B m
      · obtain ⟨m,u,k⟩ := z
        exact ih _ u k
      exact ⟨n,b,fun m c => Nat.le_of_not_lt fun d => z ⟨m,d,c⟩⟩
  rw [width,dite_eq_left w]
  exact choose_spec w

theorem lastBit (a : bound B (n+1)) (h : ¬bound B n) :
    ∃ x, B x ∧ short (n+1) x ∧ x n = true := by
  apply Classical.byContradiction
  intro no
  apply h
  intro x p t
  have b := a x p t
  apply b.close
  cases e : x n with
  | false => rfl
  | true => exact (no ⟨x,p,b,e⟩).elim

theorem shiftSpace (h : ∃ n, bound B n) : span B = short (width B) := by
  obtain ⟨a,u⟩ := attained h
  funext x
  refine propext ⟨boundedSpan a,?_⟩
  generalize width B = n at *
  cases n with
  | zero => exact span.nil
  | succ m =>
    obtain ⟨z,w,v,d⟩ := lastBit a (fun t => Nat.not_succ_le_self _ (u m t))
    exact complete (.take w ⟨_,v⟩) v d x

theorem exactRank (h : ∃ n, bound B n) : rank (span B) = 2^width B := by
  rw [shiftSpace h,dimension]
end
end Parity

/- ParityFinite -/
namespace Parity
open Classical
noncomputable section

def finite {A : Type u} (F : A → Prop) := ∃ l : List A, ∀ x, F x → x ∈ l

def ports := List.finRange 17

theorem baseFinite : finite elementary := by
  let p : List Tensor := ports.flatMap fun i => instruments.map (matchSample i)
  let q : List Tensor := ports.flatMap fun i => ports.map (agree i)
  let r : List Tensor := ports.flatMap fun i => ports.flatMap fun j => ports.map (joined i j)
  have all (i : Port) : i ∈ ports := List.mem_finRange _
  refine ⟨p++q++r,?_⟩
  rintro t (⟨a,f,h,rfl⟩|⟨a,b,rfl⟩|⟨a,b,c,rfl⟩)
  · exact List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_flatMap.mpr ⟨_,all a,List.mem_map.mpr ⟨_,h,rfl⟩⟩
  · exact List.mem_append_left _ <| List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨_,all a,List.mem_map.mpr ⟨_,all b,rfl⟩⟩
  exact List.mem_append_right _ <| List.mem_flatMap.mpr ⟨_,all a,
    List.mem_flatMap.mpr ⟨_,all b,List.mem_map.mpr ⟨_,all c,rfl⟩⟩⟩

/-- List every sublist without assuming decidable equality. -/
def samples {A : Type u} : List A → List (List A)
  | [] => [[]]
  | a::l => (samples l).flatMap fun b => [b,a::b]

def retain {A : Type u} (l : List A) (p : A → Prop) := l.filter fun t => decide (p t)

theorem sampled {A : Type u} (l : List A) (p : A → Prop) : retain l p ∈ samples l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    rw [samples]
    refine List.mem_flatMap.mpr ⟨_,ih,?_⟩
    by_cases h : p a <;> simp [retain,h]

theorem kept {A : Type u} {l : List A} {p : A → Prop} {x} : x ∈ retain l p ↔ x ∈ l ∧ p x := by
  simp [retain]

def signs (l : List Tensor) (s : Point) := retain l fun f => f s

theorem ring.invariant {l : List Tensor} {F : Family} (h : ∀ g, F g → g ∈ l)
    {p : Tensor} (b : ring F p) {s t} (e : signs l s = signs l t) : p s = p t := by
  induction b with
  | one => rfl
  | @atom g a =>
    have d : g ∈ signs l s ↔ g ∈ signs l t := by rw [e]
    exact propext (by simpa [signs,kept,h g a] using d)
  | add _ _ u v => simp only [u,v]
  | mul _ _ u v => simp only [u,v]

theorem finite.closure {F : Family} (b : finite F) : finite (ring F) := by
  obtain ⟨l,h⟩ := b
  refine ⟨(samples (samples l)).map (fun a s => signs l s ∈ a),?_⟩
  intro p z
  refine List.mem_map.mpr ⟨_,sampled (samples l) (fun a => ∃ t, signs l t = a ∧ p t),?_⟩
  funext s
  apply propext
  rw [kept]
  exact ⟨fun ⟨_,t,e,w⟩ => z.invariant h e ▸ w,fun a => ⟨sampled _ _,s,rfl,a⟩⟩

theorem stages (n : Nat) : finite (pool n) := by
  induction n with
  | zero => exact baseFinite.closure
  | succ n ih =>
    rw [pool.eq_2]
    apply finite.closure
    obtain ⟨l,g⟩ := ih
    refine ⟨(samples ports).flatMap fun a =>
      [false,true].flatMap fun b => l.map (shadow a b),?_⟩
    rintro t ⟨a,b,f,z,rfl⟩
    refine List.mem_flatMap.mpr ⟨_,sampled ports (fun i => i ∈ a),
      List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨_,g _ z,?_⟩⟩⟩
    funext s
    simp [shadow,parallel,kept,ports,List.mem_finRange]
attribute [local irreducible] depth

theorem cutoff : ∃ n, bound bank n := by
  obtain ⟨l,g⟩ := stages depth
  have e (w : List Row) : ∃ n, ∀ f ∈ w, (∃ k, short k f) → short n f := by
    induction w with
    | nil => exact ⟨0,by simp⟩
    | cons f w ih =>
      obtain ⟨n,d⟩ := ih
      by_cases h : ∃ k, short k f
      · obtain ⟨k,v⟩ := h
        refine ⟨k+n,?_⟩
        intro x u t
        rcases List.mem_cons.mp u with rfl|b
        · exact v.up (by omega)
        exact (d _ b t).up (by omega)
      refine ⟨n,?_⟩
      intro x u t
      exact d _ ((List.mem_cons.mp u).resolve_left (by rintro rfl;contradiction)) t
  obtain ⟨n,b⟩ := e (l.map trace)
  refine ⟨n,?_⟩
  rintro _ ⟨f,h,rfl⟩
  exact b _ (List.mem_map.mpr ⟨_,g _ h,rfl⟩)
end
end Parity

/- ParityLogic -/
namespace Parity
open Classical
noncomputable section
variable {p q : Tensor} {n m : Nat}

theorem pool.same (a : pool n p) (h : ∀ s, p s ↔ q s) : pool n q :=
  (show p = q from funext fun s => propext (h s)) ▸ a

theorem unit (n) : pool n (fun _ => True) := by
  cases n with
  | zero => exact ring.one
  | succ => rw [pool.eq_2]; exact ring.one

theorem pool.times (a : pool n p) (b : pool n q) :
    pool n (fun s => p s ∧ q s) := by
  cases n with
  | zero => exact ring.mul a b
  | succ => rw [pool.eq_2] at *;exact ring.mul a b

theorem pool.neg (a : pool n p) : pool n (fun s => ¬p s) := by
  have t := unit n
  have u : pool n (fun s => p s ≠ True) := by
    cases n with
    | zero => exact ring.add a t
    | succ => rw [pool.eq_2] at *;exact ring.add a t
  exact u.same fun _ => by simp

theorem pool.implies (a : pool n p) (b : pool n q) : pool n (fun s => p s → q s) :=
  (a.times b.neg).neg.same (fun _ => by simp)

theorem pool.image (a : pool n p) (w : List Port) (b) : pool (n+1) (shadow w b p) := by
  rw [pool.eq_2]
  exact ring.atom ⟨w,b,_,a,rfl⟩

theorem pool.keep (a : pool n p) : pool (n+1) p := by
  apply (a.image [] false).same
  intro s
  constructor
  · rintro ⟨t,⟨b,g⟩,u⟩
    have z : s = t := Prod.ext (funext fun i => b i (by simp)) (g rfl)
    exact z.symm ▸ u
  exact fun u => ⟨s,⟨fun _ _ => rfl,fun _ => rfl⟩,u⟩

theorem pool.raise (a : pool n p) (e : n ≤ m) : pool m p := by
  induction e with
  | refl => exact a
  | step _ h => exact h.keep

theorem first (h : elementary p) (n) : pool n p :=
  pool.raise (n:=0) (ring.atom h) (Nat.zero_le n)

theorem allAt {I : Type u} (l : List I) (g : I → Tensor) (a : ∀ i ∈ l, pool n (g i)) :
    pool n (fun s => ∀ i ∈ l, g i s) := by
  induction l with
  | nil => exact (unit n).same fun _ => by simp
  | cons i l ih =>
    have k := a i List.mem_cons_self
    have z := ih (fun j u => a j (List.mem_cons_of_mem _ u))
    exact (k.times z).same (fun _ => by simp)

theorem someAt {I : Type u} (l : List I) (g : I → Tensor) (a : ∀ i ∈ l, pool n (g i)) :
    pool n (fun s => ∃ i ∈ l, g i s) :=
  (allAt l (fun i s => ¬g i s) fun i u => (a i u).neg).neg.same fun _ => by simp

theorem constant (n) (c : Prop) : pool n (fun _ => c) := by
  by_cases b : c
  · exact (unit n).same fun _ => iff_of_true trivial b
  exact (unit n).neg.same fun _ => by simp [b]
end
end Parity

/- ParityFusion -/
namespace Parity
open Classical
noncomputable section
open Caucus (Dossier code bond path)

def realize (p : Key) : Dossier := p.val Dossier code bond

def collapse {A : Type 5} (a : Sign → A) (f : A → A → A) : Locks.Object → A
  | .literal n d => a (n,d)
  | .pair l r => f (collapse a f l) (collapse a f r)

def eval {A : Type 5} (a : Sign → A) (f : A → A → A) (z : Dossier) :=
  collapse a f (choose (Caucus.onto z))

theorem computation {A : Type 5} (a : Sign → A) (f : A → A → A) (x : Locks.Object) :
    eval a f (path x) = collapse a f x := by
  rw [eval,Caucus.oneToOne (choose_spec (Caucus.onto (path x)))]

theorem foldFirst (p : Key) (A : Type 5) (a : Sign → A) (f : A → A → A) :
    eval a f (realize p) = p.val A a f := by
  apply p.property Dossier A code a bond f (eval a f)
  · intro t
    exact computation a f (.literal t.1 t.2)
  intro u v
  obtain ⟨x,rfl⟩ := Caucus.onto u
  obtain ⟨y,rfl⟩ := Caucus.onto v
  rw [computation,computation]
  exact computation a f (.pair x y)

theorem unique {x y : Key} (e : realize x = realize y) : x = y := by
  apply Subtype.ext
  funext A a f
  rw [← foldFirst,← foldFirst y,e]

theorem allPaths (x : Dossier) : ∃ u, realize u = x := by
  obtain ⟨s,h⟩ := x
  induction h with
  | one a => exact ⟨symbol a,rfl⟩
  | two _ _ l r =>
    obtain ⟨u,a⟩ := l
    obtain ⟨v,b⟩ := r
    exact ⟨fuse u v,congr (congrArg bond a) b⟩

def repr (x : Dossier) := choose (allPaths x)

@[simp] theorem realized (x : Dossier) : realize (repr x) = x := choose_spec (allPaths _)

@[simp] theorem reflected (u : Key) : repr (realize u) = u := unique (realized _)

theorem reflectPair (x y : Dossier) : repr (bond x y) = fuse (repr x) (repr y) := by
  apply unique
  rw [realized]
  exact (congr (congrArg bond (realized x)) (realized y)).symm
end
end Parity

/- ParitySampleMap -/
namespace Parity
open Classical
noncomputable section
open Caucus (Dossier Form Page Field)

def channel.{i} (s : Stereo.{i}) : Page.{i} :=
  ⟨box (s false).atNow,box (s true).atNow,(s false).dst,(s false).arrow,
    (s false).earlier,fun b => (s b).extra⟩

def stereo.{i} (p : Page.{i}) : Stereo.{i}
  | false => ⟨p.owner.1,p.target,p.owner.2,p.archive,p.send,p.keys false⟩
  | true => ⟨p.other.1,p.other.1,p.other.2,[],id,p.keys true⟩

@[simp] theorem replay {p : Page.{u}} : channel (stereo p) = p := by
  obtain ⟨x,y,t,f,a,b⟩ := p
  have e : (fun i => (stereo (Page.mk x y t f a b) i).extra) = b := by
    funext i
    cases i <;> rfl
  unfold channel
  rw [e]
  rfl

def decode (s : Sample) : Form :=
  ⟨fun v => realize (s.key v),s.count,channel s.u,channel s.v,channel s.w,channel s.z⟩

def feed (p : Form) : Sample :=
  ⟨fun v => repr (p.name v),p.balance,stereo p.a,stereo p.b,stereo p.c,stereo p.d⟩

@[simp] theorem reproduce (p) : decode (feed p) = p := by
  simp only [decode,feed,replay,realized]

def covers (l : List Field) (u : List Probe) :=
  ∀ f ∈ l, ∃ g ∈ u, ∀ s : Sample, realize (g s) = f (decode s)

def indexProbe {A : Type u} (a : A → List Key) (s : Sample → A) (i : Nat) : Probe :=
  fun y => ((a (s y))[i]?).getD (natKey 0)

theorem rearrange {A : Type u} {l : List Field} {a : A → List Key} {n} {s}
    (indices : List Nat) (valid : ∀ i ∈ indices, i < n)
    (e : l.map (fun f x => f (decode x)) =
      indices.map (fun i x => realize (indexProbe a s i x))) :
    covers l (probes a n s) := by
  intro f u
  have m : (fun x => f (decode x)) ∈ indices.map (fun i x => realize (indexProbe a s i x)) := by
    rw [← e]
    exact List.mem_map_of_mem u
  obtain ⟨i,b,h⟩ := List.mem_map.mp m
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr (valid _ b),rfl⟩,congrFun h⟩

theorem covers.sum {a b c} (p : covers a c) (q : covers b c) : covers (a++b) c := by
  intro f e
  rcases List.mem_append.mp e with u|u
  · exact p _ u
  exact q _ u

theorem covers.sub {a b c} (p : covers a b) (h : b ⊆ c) : covers a c := by
  intro f u
  obtain ⟨g,v,w⟩ := p f u
  exact ⟨g,h v,w⟩
end
end Parity

/- ParityWiring -/
namespace Parity
open Classical
noncomputable section
open Caucus (lens account publicFields printHigh printed)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem counts : covers (lens account 12 (fun v => v)) (probes basis 34 (fun z => z)) :=
  rearrange [0,1,4,5,8,9,10,11,6,7,12,13] (by simp) rfl

theorem fixed : covers (publicFields.map (fun a _ => a)) (probes basis 34 (fun z => z)) :=
  rearrange [2,3,22,21,20,19,18,23,25,26,24,28,29,30,31,32,33] (by simp) rfl

theorem banks.{i} (C : Caucus.Form → Caucus.Page.{i}) (s : Sample → Stereo.{i})
    (e : ∀ x, C (decode x) = channel (s x)) (f : Data.{i} → Key) (g : Type i → Key)
    (d : Data.{i} → Key) :
    covers (lens (printed (realize ∘ f) (realize ∘ g) (realize ∘ d)) 31 C)
      (probes (observations f g d) 50 s) := by
  apply rearrange [0,9,1,2,7,3,4,5,6,15,38,45,39,46,41,48,40,47,36,43,37,
    18,27,19,20,25,21,22,23,24,33] (by simp)
  simp only [lens,List.map_map,Function.comp_def,e]
  rfl

theorem boost.{i,j} (C : Caucus.Form → Caucus.Page.{i}) (s : Sample → Stereo.{i})
    (e : ∀ x, C (decode x) = channel (s x))
    (f : Data.{max i j} → Key) (g : Type (max i j) → Key) :
    covers (lens (printHigh.{i,j} (realize ∘ f) (realize ∘ g)) 21 C)
      (probes (raised.{i,j} f g) 32 s) := by
  apply rearrange [14,23,15,16,21,17,18,19,20,29,2,9,3,10,5,12,4,11,0,7,1] (by simp)
  simp only [lens,List.map_map,Function.comp_def,e]
  rfl
end
end Parity

/- ParityCoverage -/
namespace Parity
open Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem coverage : covers Caucus.fields instruments := by
  refine ((((((counts).sub ?_).sum
    ((fixed).sub ?_)).sum
    ((((((banks Caucus.Form.a Sample.u (fun _ => rfl) t0 ty0 (fun x => t1 (box x))).sub ?_).sum
       ((boost.{0,0} Caucus.Form.a Sample.u (fun _ => rfl) t0 ty0).sub ?_)).sum
       ((boost.{0,1} Caucus.Form.a Sample.u (fun _ => rfl) t1 ty1).sub ?_)).sum
       ((boost.{0,2} Caucus.Form.a Sample.u (fun _ => rfl) t2 ty2).sub ?_)).sum
       ((boost.{0,3} Caucus.Form.a Sample.u (fun _ => rfl) t3 ty3).sub ?_))).sum
    (((((banks Caucus.Form.b Sample.v (fun _ => rfl) t1 ty1 (fun x => t2 (box x))).sub ?_).sum
       ((boost.{1,1} Caucus.Form.b Sample.v (fun _ => rfl) t1 ty1).sub ?_)).sum
       ((boost.{1,2} Caucus.Form.b Sample.v (fun _ => rfl) t2 ty2).sub ?_)).sum
       ((boost.{1,3} Caucus.Form.b Sample.v (fun _ => rfl) t3 ty3).sub ?_))).sum
    ((((banks Caucus.Form.c Sample.w (fun _ => rfl) t2 ty2 (fun x => t3 (box x))).sub ?_).sum
       ((boost.{2,2} Caucus.Form.c Sample.w (fun _ => rfl) t2 ty2).sub ?_)).sum
       ((boost.{2,3} Caucus.Form.c Sample.w (fun _ => rfl) t3 ty3).sub ?_))).sum
    (((banks Caucus.Form.d Sample.z (fun _ => rfl) t3 ty3 t4).sub ?_).sum
       ((boost.{3,3} Caucus.Form.d Sample.z (fun _ => rfl) t3 ty3).sub ?_))
  all_goals
    intro x h
    unfold instruments
    repeat' first | exact h | exact List.mem_append_right _ h | apply List.mem_append_left
end
end Parity

/- ParityLinks -/
namespace Parity
open Classical
noncomputable section
open Caucus (Field)

def inspects (n : Nat) (f : Field) :=
  ∀ i : Port, pool n (fun s => realize (s.1 i) = f (decode s.2))

theorem reads {f} (h : f ∈ Caucus.fields) (n) : inspects n f := by
  intro i
  obtain ⟨g,w,e⟩ := coverage f h
  apply (first (p:=matchSample i g) (.inl ⟨_,_,w,rfl⟩) n).same
  intro s
  rw [← e]
  exact ⟨congrArg realize,unique⟩

theorem fresh (a : Port) : ∃ b c : Port, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_cases e : a = 0
  · subst a;exact ⟨1,2,by decide⟩
  by_cases d : a = 1
  · subst a;exact ⟨0,2,by decide⟩
  exact ⟨0,1,e,d,by decide⟩

theorem inspects.fork {n f g} (u : inspects n f) (v : inspects n g) :
    inspects (n+1) (fun t => Caucus.bond (f t) (g t)) := by
  intro i
  obtain ⟨j,k,x,y,z⟩ := fresh i
  have w := first (p:=joined i j k) (.inr (.inr ⟨_,_,_,rfl⟩)) n
  apply ((w.times ((u j).times (v k))).image [j,k] false).same
  intro s
  constructor
  · rintro ⟨t,⟨e,c⟩,a,b,d⟩
    have m := e i (by simp [x,y])
    change t.1 i = _ at a
    simp only [m,c rfl,a,← b,← d]
    rfl
  intro a
  let r : Port → Key := fun l => if l = j then repr (f (decode s.2))
    else if l = k then repr (g (decode s.2)) else s.1 l
  refine ⟨(r,s.2),⟨?_,fun _ => rfl⟩,?_,?_,?_⟩
  · intro b h
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp [r,h.1,h.2]
  · simp only [joined,r,x,y,Ne.symm z,↓reduceIte]
    rw [← reflectPair]
    exact unique (a.trans (realized _).symm)
  · simp [r]
  simp [r,Ne.symm z]

theorem index {n f} (h : f ∈ Caucus.dictionary n) : inspects n f := by
  induction n generalizing f with
  | zero => exact reads h _
  | succ n ih =>
    rw [Caucus.dictionary.eq_2] at h
    rcases List.mem_append.mp h with u|u
    · exact reads u _
    obtain ⟨x,a,u⟩ := List.mem_flatMap.mp u
    obtain ⟨y,b,rfl⟩ := List.mem_map.mp u
    exact (ih a).fork (ih b)
end
end Parity

/- ParityFiling -/
namespace Parity
open Classical
noncomputable section
open Caucus (Role Field Profile Vote)

abbrev Chart := Role → Port

def faithful (e : Chart) := ∀ i j, e i = e j → i = j

def pull (e : Chart) (s : Point) : Profile := fun i => realize (s.1 (e i))

def readsVote (n : Nat) (p : Vote) := ∀ e, faithful e → pool n (fun s => p (pull e s))

theorem file {l : List (Role × Field)} (h : ∀ x ∈ l, x ∈ Caucus.requests) :
    readsVote 6 (Caucus.filed l) := by
  intro e _
  let g : Role × Field → Tensor := fun a s => pull e s a.1 = a.2 (decode s.2)
  have t : ∀ a ∈ l, pool 5 (g a) := by
    intro a b
    obtain ⟨i,_,w⟩ := List.mem_flatMap.mp (h _ b)
    obtain ⟨f,d,rfl⟩ := List.mem_map.mp w
    exact index d (e i)
  apply ((allAt l g t).image [] true).same
  intro s
  constructor
  · rintro ⟨z,⟨q,_⟩,u⟩
    have k : s.1 = z.1 := funext fun _ => q _ (by simp)
    exact ⟨decode z.2,fun a m => by unfold pull;rw [k];exact u _ m⟩
  rintro ⟨u,a⟩
  refine ⟨(s.1,feed u),⟨fun _ _ => rfl,by simp⟩,?_⟩
  intro j w
  simp only [g,reproduce]
  exact a _ w

def replace (e : Chart) (p : Profile) (s : Point) : Point :=
  (fun i => if h : ∃ j, e j = i then repr (p (choose h)) else s.1 i,s.2)

theorem matchProfile {e} (k : faithful e) (p : Profile) (s : Point) :
    pull e (replace e p s) = p := by
  funext j
  have a : ∃ l, e l = e j := ⟨j,rfl⟩
  simp only [pull,replace,dite_eq_left a,realized,k (choose a) j (choose_spec a)]

theorem matchOpen (e : Chart) {u p s} (a : Caucus.district u (pull e s) p) :
    parallel (u.map e) false s (replace e p s) := by
  refine ⟨?_,fun _ => rfl⟩
  intro i b
  unfold replace
  dsimp
  split
  · rename_i h
    have d : choose h ∉ u := fun y => b (List.mem_map.mpr ⟨_,y,choose_spec h⟩)
    rw [← a _ d,pull,choose_spec h,reflected]
  rfl

theorem matchBack {e} (k : faithful e) {u : List Role} {s t} (a : parallel (u.map e) false s t) :
    Caucus.district u (pull e s) (pull e t) := by
  intro j b
  have h : e j ∉ u.map e := by
    intro c
    obtain ⟨i,p,d⟩ := List.mem_map.mp c
    exact b (k _ _ d ▸ p)
  exact congrArg realize (a.1 _ h)
end
end Parity

/- ParityBallot -/
namespace Parity
open Classical
noncomputable section
open Caucus (Roster Vote Conflict Role full)

theorem check (v : Roster) (r : Conflict) (g : Nat → Tensor) {n} (h : ∀ i ∈ v, pool n (g i)) :
    pool n (fun s => full r v (fun i => g i s)) := by
  let accept := fun x y s => g x s → g y s → r x y → x = y
  let covers := fun x y s => r x y ∧ g y s
  have one (x) (u : x ∈ v) : pool n (fun s => ∀ y ∈ v, accept x y s) :=
    allAt v (accept x) (fun y a => (h _ u).implies ((h _ a).implies (constant _ _)))
  have two (x) : pool n (fun s => ∃ y ∈ v, covers x y s) :=
    someAt v (covers x) (fun _ a => (constant _ _).times (h _ a))
  exact (allAt _ _ one).times (allAt v _ fun x _ => two x)

theorem closure {n} {v : Roster} {a : Nat → Vote} (h : ∀ i ∈ v, readsVote n (a i))
    (r : Conflict) (u : List Role) : readsVote (n+1) (Caucus.session v r u a) := by
  intro e k
  have b := check v r (fun i s => a i (pull e s)) (fun i d => h i d e k)
  apply (b.neg.image (u.map e) false).neg.same
  intro s
  constructor
  · intro p f q
    apply Classical.byContradiction
    intro y
    refine p ⟨_,matchOpen e q,?_⟩
    simpa only [matchProfile k] using y
  rintro p ⟨t,c,z⟩
  exact z (p _ (matchBack k c))

theorem ballot {n p} (h : Caucus.ballot n p) : readsVote (6+n) p := by
  induction n generalizing p with
  | zero =>
    rw [Caucus.ballot] at h
    obtain ⟨w,u,rfl⟩ := h
    exact file u
  | succ n ih =>
    rw [Caucus.ballot] at h
    obtain ⟨v,r,u,a,_,b,rfl⟩ := h
    exact closure (v:=v) (a:=a) (fun i x => ih (b i x)) _ _
end
end Parity

/- ParityCharts -/
namespace Parity
open Classical
noncomputable section
open Caucus (Role)
open Tickets.Axis
attribute [local irreducible] depth Caucus.rounds Tickets.height

def left : Chart
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

def right : Chart
  | none => 5
  | some p => left (some p)

theorem lChart : faithful left := by
  rintro (_|⟨(_|_),(_|_)⟩) (_|⟨(_|_),(_|_)⟩) <;> decide

theorem rChart : faithful right := by
  rintro (_|⟨(_|_),(_|_)⟩) (_|⟨(_|_),(_|_)⟩) <;> decide

theorem connected {s : Point} {j : Nat} (b : agree 5 1 s)
    (q : ∀ a, pull left s (Caucus.group a) = Caucus.mark j) :
    pull right s = Caucus.delegate j := by
  funext k
  rcases k with (_|⟨(_|_),(_|_)⟩)
  · exact (congrArg realize b).trans (q north)
  · exact q north
  · exact q east
  · exact q south
  exact q west

theorem spaceBound {m d : Nat} (q : m + 4 ≤ d) : 6 + 2^m + 1 ≤ 2^d := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) q
  rw [Nat.pow_add] at a
  have b : 0 < 2^m := Nat.pow_pos (by decide)
  omega

set_option exponentiation.threshold 131072 in
theorem room : 6 + Caucus.rounds + 1 ≤ depth := by
  have h : Caucus.fields.length * (Caucus.fields.length-1) / 2 + 4 ≤ 2^17 := by
    rw [Caucus.fieldCount]
    decide
  delta depth Caucus.rounds
  exact spaceBound h

def wrap (g : Locks.Gate) (p : Caucus.Vote) : Tensor :=
  fun s => agree 5 1 s ∧ Caucus.equal (pull left s) ∧
    Caucus.affirm g (pull left s) ∧ p (pull right s)

theorem test {g p} (a : Spectrum.binary g) (h : Caucus.ballot Caucus.rounds p) :
    pool (6 + Caucus.rounds) (wrap g p) := by
  have u := ballot h right rChart
  have v := ballot ((Caucus.matching a).later
    (Nat.le_trans (Nat.le_add_right _ 4) Caucus.room)) left lChart
  have t := ballot (Caucus.sameNumber.later (Nat.zero_le Caucus.rounds)) left lChart
  exact (first (p:=agree 5 1) (.inr (.inl ⟨_,_,rfl⟩)) _).times (t.times (v.times u))
end
end Parity

/- ParityTrace -/
namespace Parity
open Classical
noncomputable section
attribute [local irreducible] depth Caucus.rounds Caucus.population
open Caucus (mark delegate group)

def hidden : List Port := [1,2,3,4,5]

def testRow (g : Locks.Gate) (p : Caucus.Vote) :=
  trace (shadow hidden true (wrap g p))

theorem inBank {g p} (a : Spectrum.binary g) (h : Caucus.ballot Caucus.rounds p) :
    bank (testRow g p) :=
  ⟨_,((test a h).image hidden true).raise room,rfl⟩

def board (i j : Nat) : Point :=
  (fun k => if k ∈ hidden then natKey j else natKey i, feed (Caucus.blank 0))

theorem fixedBoard (i j) : pull left (board i j) none = mark i := rfl

theorem otherBoard (i j) (x) : pull left (board i j) (group x) = mark j := by
  rcases x with ⟨(_|_),(_|_)⟩ <;> rfl

theorem linked (i j) : agree 5 1 (board i j) := rfl

theorem run {g p i} : testRow g p i = true ↔ ∃ j, p (delegate j) ∧ g i j := by
  rw [testRow,trace,decide_eq_true_eq]
  constructor
  · rintro ⟨_,s,⟨e,_⟩,d,⟨j,u⟩,a,b⟩
    have x : pull left s none = mark i := congrArg realize (e 0 (by decide)).symm
    exact ⟨j,connected d u ▸ b,(Caucus.result x u).mp a⟩
  rintro ⟨j,v,h⟩
  refine ⟨(board i j).2,board i j,⟨?_,by simp⟩,linked i j,
    ⟨j,otherBoard i j⟩,(Caucus.result (fixedBoard i j) (otherBoard i j)).mpr h,?_⟩
  · intro k b
    simp [board,b]
  rw [connected (linked i j) (otherBoard i j)]
  exact v

set_option exponentiation.threshold 131072 in
/-- Sixteen ports would provide too few projection rounds for this translation. -/
theorem sixteen : 2^(2^16) < Caucus.rounds := by
  have a : 2^16 < Caucus.fields.length*(Caucus.fields.length-1)/2 := by
    rw [Caucus.fieldCount]
    decide
  delta Caucus.rounds
  exact Nat.pow_lt_pow_right (by decide) a
end
end Parity

/- ParityWidth -/
namespace Parity
open Classical
noncomputable section
open Caucus (population rounds)
attribute [local irreducible] depth rounds population

theorem beyond (l : List Nat) (a : l.Nodup) (h : 0 < l.length) :
    ∃ j ∈ l, l.length ≤ j+1 := by
  apply Classical.byContradiction
  intro no
  have e : l ⊆ List.range (l.length - 1) := by
    intro i c
    apply List.mem_range.mpr
    exact Nat.lt_of_not_ge (fun u => no ⟨_,c,by omega⟩)
  have x := a.length_le_of_subset e
  rw [List.length_range] at x
  omega

theorem ceil (f : Nat → Nat) (l : List Nat) : ∃ n, ∀ i ∈ l, f i < n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨f a+1+n,?_⟩
    intro i p
    rcases List.mem_cons.mp p with rfl | u
    · omega
    have := h i u
    omega

theorem widthBound {f : Nat → Nat} (g : Spectrum.binary (fun i j => i ≤ f j))
    {p l} (v : Caucus.ballot rounds p) (e : Caucus.electorate p l) {j} (k : j ∈ l) :
    f j < width bank := by
  obtain ⟨n,a⟩ := ceil f l
  let x := testRow (fun i j => i ≤ f j) p
  have u : short n x := by
    intro i h
    cases z : x i with
    | false => rfl
    | true =>
      obtain ⟨r,b,w⟩ := run.mp z
      exact False.elim (Nat.not_le_of_gt (a r ((e.2 r).mpr b)) (Nat.le_trans h w))
  have t : x (f j) = true := run.mpr ⟨j,(e.2 j).mp k,Nat.le_refl _⟩
  apply Nat.lt_of_not_ge
  intro h
  have w := (attained cutoff).1 x (inBank g v) ⟨_,u⟩ _ h
  simp [t] at w

theorem prices {H : Nat → Nat} (g : Spectrum.binary (fun i j => i ≤ H (3^(j+1))))
    (h : 0 < population) : ∃ n, 3^population ≤ n ∧ H n < width bank := by
  obtain ⟨p,l,v,e,w⟩ := Caucus.achieved.1
  obtain ⟨j,k,t⟩ := beyond l e.1 (w.symm ▸ h)
  rw [w] at t
  exact ⟨_,Nat.pow_le_pow_right (by decide) t,widthBound g v e k⟩
end
end Parity

/- OrbitRules -/
namespace Orbit
open Classical
noncomputable section
open Substitution (Shift cross)
open Strata (ring)

abbrev Turn := Shift → Shift

abbrev Climb := Turn → Turn

def circuit (f : Climb) (w : Turn) : Nat → Turn
  | 0 => w
  | n+1 => f (circuit f w n)

def beyond (f : Climb) (w : Turn) (v : Shift) (u : Strata.Update)
    (t : Spectrum.Map) (p : Nat → Nat) (x : Nat) :=
  circuit f w (p x) v u t p x

def flight := beyond (beyond cross) ring Spectrum.chorus
  (Spectrum.chorus Cadence.sweep) Cadence.flight

def height (p : Nat → Nat) (x : Nat) := p (flight (Crescendo.height p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p (3^(j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ i ≤ limit (3^(j+1)) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Orbit

/- HarmonicsOrbit -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.or_circuit {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires Clock (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))))) e (fun _ _ => @Orbit.circuit) 1960 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := h5.map h5
    let h9 := h6.map (h5.map (Form.num.map h5))
    let h10 := e.with h9
    let h11 := h10.with h6
    let h12 := h11.with h5
    let h15 := ((h9.here e).under h6).under h5
    let h17 := (h6.here h10).under h5
    let h19 := h5.here h11
    let h26 := h12.with Form.num
    let h28 := h17.under Form.num
    let h31 := ((h15.under Form.num).ap h28).ap (h19.under Form.num)
    let h32 := Form.num.here h12
    let h40 := h6.every (h5.every (Form.num.every ((h31.ap (h32.succ)).test (h28.ap (h31.ap h32)))))
    refine h9.solve ((h6.every (h5.every ((((h15.ap h17).ap h19).ap (Gate.nat 0 h12)).test h19))).and h40) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Orbit.circuit.eq_2,b,← h]
    rintro rfl
    exact ⟨Orbit.circuit.eq_1,Orbit.circuit.eq_2⟩
  decide

theorem Gate.or_beyond {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) (wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))))) e (fun _ _ => @Orbit.beyond) 2290 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := h5.map h5
    let h7 := e.with h6
    let h8 := h7.with h5
    let h9 := h8.with h4
    let h10 := h9.with h3
    let h11 := h10.with h2
    let h12 := h11.with h1
    let h21 := ((((((h6.here e).under h5).under h4).under h3).under h2).under h1).under Form.num
    let h28 := (((((h5.here h7).under h4).under h3).under h2).under h1).under Form.num
    let h31 := (h1.here h11).under Form.num
    let h32 := Form.num.here h12
    let h39 := ((((h4.here h8).under h3).under h2).under h1).under Form.num
    let h44 := (((h3.here h9).under h2).under h1).under Form.num
    let h48 := ((h2.here h10).under h1).under Form.num
    let h49 := ((((((Gate.or_circuit (h12.with Form.num)).ap h21).ap h28).ap (h31.ap h32)).ap h39).ap h44).ap h48
    let h55 := h3.abstract h3 (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num ((h49.ap h31).ap h32))))
    exact (h6.abstract h6 (h5.abstract h5 (h4.abstract h4 h55)))
  decide

theorem Gate.or_flight {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Orbit.flight) 2480 := by
  apply Gate.grow
  · let h1 := Gate.or_beyond e
    let h7 := Gate.sp_chorus e
    let h12 := Gate.cad_flight e
    let h13 := ((((h1.ap (h1.ap (Gate.su_cross e))).ap (Gate.st_ring e)).ap h7).ap (h7.ap (Gate.cad_sweep e))).ap h12
    exact h13
  decide

theorem Gate.or_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Orbit.height) 2670 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.or_flight h3).ap ((Gate.cr_height h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.or_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Orbit.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h23 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h25 := ((Gate.or_height h4).ap h6).ap (((Gate.l_pow h4).ap (Gate.nat 3 h4)).ap h23)
    let h26 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h25
    let h30 := Form.num.map Form.truth
    exact (Form.num.abstract h30 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h26))))
  decide
end
end Harmonics

/- OrbitGrowth -/
namespace Orbit
open Classical
noncomputable section
open Chime TreeColors Spectrum Strata Substitution

theorem encoded : Spectrum.binary (fun i j => i ≤ limit (3^(j+1))) :=
  fromBox condition (Harmonics.Gate.or_condition Harmonics.desk Harmonics.Form.num) _ answers

structure expands (F : Climb) : Prop where
  again : ∀ {W}, enlarges W → enlarges (F W)
  margin : ∀ {W V U T p x}, enlarges W → grows V → pushes U → rising T → fast p → 256 ≤ x →
    2 * W V U T p x < F W V U T p x
variable {F : Climb} {W : Turn} {V : Shift} {U : Update} {T : Map} {p : Rate} {n m x : Nat}

theorem expands.each (a : expands F) (w : enlarges W) (n) :
    enlarges (circuit F W n) := by
  induction n with
  | zero => exact w
  | succ _ g => exact a.again g

theorem expands.order (a : expands F) (w : enlarges W) (g : grows V) (l : pushes U)
    (u : rising T) (s : fast p) (h : 256 ≤ x) (b : n ≤ m) :
    circuit F W n V U T p x ≤ circuit F W m V U T p x := by
  induction b with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have e := a.margin (a.each w k) g l u s h
    rw [circuit]
    omega

theorem expands.higher (a : expands F) (w : enlarges W) (g : grows V) (l : pushes U)
    (u : rising T) (s : fast p) (h : 256 ≤ x) (r : n < p x) :
    2 * circuit F W n V U T p x < beyond F W V U T p x :=
  Nat.lt_of_lt_of_le (a.margin (a.each w n) g l u s h) (a.order w g l u s h (n:=n+1) r)

theorem expands.next (a : expands F) : expands (beyond F) where
  again w := {
    again g := {
      again l := {
        rise := fun u p s x h => (((a.each w (p x)).again g).again l).rise u p s x h
        carry := fun u v p q s t d x y h b => Nat.le_trans
          ((((a.each w (p x)).again g).again l).carry u v p q s t d x y h b)
          (a.order w g l u t (Nat.le_trans h b) (d _ _ h b))
        margin := fun u s h => (((a.each w _).again g).again l).margin u s h
      }
      margin := fun l u s h => ((a.each w _).again g).margin l u s h
    }
    margin := fun g l u s h => (a.each w _).margin g l u s h
  }
  margin w g l u s h := a.higher w g l u s h (n:=0) (by have := s _ h;omega)

theorem root : expands cross where
  again w := w.next
  margin w g l u s h := w.higher g l u s h (n:=1) (by have := s _ h;omega)

theorem swift : rising flight :=
  (((root.next.next.again ground).again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem lift : lifts flight :=
  (((root.next.next.again ground).again Strata.base).again diagonal.more).carry
    Cadence.takesOff Cadence.carries

theorem measure : Spectrum.pays (flight (ArrowRows.step (Summit.count Summit.rank100))) limit :=
  Crescendo.measure.raise lift swift
end
end Orbit

/- OrbitVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false
attribute [local irreducible] Caucus.rounds Caucus.population Parity.depth hundredthEntry
  hundredFirstEntry Parity.width

theorem hundredFirstExact (n) : Parity.rank (Parity.short n) = 2^n := Parity.dimension n

theorem hundredFirstAttained :
    ∃ l, Parity.correct (Parity.span Parity.bank) l ∧ l.length = 2^Parity.width Parity.bank ∧
      ∀ u, Parity.correct (Parity.span Parity.bank) u → l.length ≤ u.length := by
  rw [Parity.shiftSpace Parity.cutoff]
  generalize Parity.width Parity.bank = n
  refine ⟨_,Parity.fullBoard n,?_,?_⟩
  · simp [Parity.allRows,Parity.chainCount]
  intro u p
  simpa [Parity.allRows,Parity.chainCount] using Parity.lower p

theorem hundredFirstWidth : Parity.bound Parity.bank (Parity.width Parity.bank) ∧
    ∀ n, Parity.bound Parity.bank n → Parity.width Parity.bank ≤ n := Parity.attained Parity.cutoff

theorem hundredFirstCount : hundredFirstEntry = 2^Parity.width Parity.bank := by
  unfold hundredFirstEntry Parity.total
  exact Parity.exactRank Parity.cutoff

theorem hundredFirstRounds :
    2^(2^16) < Caucus.rounds ∧ 6 + Caucus.rounds + 1 ≤ Parity.depth :=
  ⟨Parity.sixteen,Parity.room⟩

theorem hundredFirstTransfer {p g} (h : Caucus.ballot Caucus.rounds p) (a : Spectrum.binary g) :
    ∃ r, Parity.bank r ∧ ∀ i, r i = true ↔ ∃ j, p (Caucus.delegate j) ∧ g i j :=
  ⟨_,Parity.inBank a h,fun _ => Parity.run⟩

theorem hundredFirstPrice : ∃ n, hundredthEntry ≤ n ∧ Orbit.limit n < Parity.width Parity.bank := by
  have pos (a m : Nat) (v : 256 ≤ a) (e : a = 3^m) : 0 < m := by
    cases m with
    | zero => rw [e] at v; contradiction
    | succ k => exact Nat.zero_lt_succ k
  have b := pos _ _ hundredthLarge hundredthCommittees
  rw [hundredthCommittees]
  exact Parity.prices Orbit.encoded b
namespace Summit

def rank101 := Orbit.flight (step (count rank100))

theorem extent101 {x} (w : fits x hundredthEntry) :
    2^(step (count rank101) x) + 1 < Parity.width Parity.bank := by
  obtain ⟨m,h,g⟩ := hundredFirstPrice
  exact Nat.lt_of_le_of_lt (Orbit.measure ⟨w.1,Nat.le_trans w.2 h⟩) g

theorem tiles101 {x} (w : fits x hundredthEntry) :
    2^(2^(step (count rank101) x) + 1) < hundredFirstEntry := by
  rw [hundredFirstCount]
  exact Nat.pow_lt_pow_right (by decide) (extent101 w)

theorem measured101 {x} (w : fits x hundredthEntry) :
    2^(step (count rank101) x) < hundredFirstEntry :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_succ _) Nat.lt_two_pow_self) (tiles101 w)

theorem transfer101 {x} (w : fits x hundredthEntry) :
    fits (step (count rank101) x) hundredFirstEntry ∧
    step (count rank101) x < hundredFirstEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured101 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank101 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem hundredFirstJump :
    repeatOp unit (Summit.count Summit.rank101 hundredthEntry) hundredthEntry < hundredFirstEntry :=
  (Summit.transfer101 ⟨hundredthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredFirstWins : hundredthEntry < hundredFirstEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredthLarge))
    (Fresh.single hundredthLarge PlotScale.hundredFirstJump)

theorem hundredFirstLarge : 256 ≤ hundredFirstEntry :=
  Nat.le_trans hundredthLarge (Nat.le_of_lt hundredFirstWins)
end
end TreeColors
