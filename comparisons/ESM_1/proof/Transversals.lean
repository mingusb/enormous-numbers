import Signals


/- RooksPlacement -/
namespace Rooks
open Classical
noncomputable section

abbrev Grid := Nat → Nat → Prop

def frontier (g : Grid) (i j : Nat) :=
  g i j ∧ ∀ a b, a ≤ i → b ≤ j → g a b → a = i ∧ b = j

def board (games : List Grid) : Grid :=
  fun i j => ∃ g ∈ games, frontier g i j

def separate (n : Nat) (f : Nat → Nat) :=
  ∀ i j, i < n → j < n → f i = f j → i = j

def placement (B : Grid) (n : Nat) :=
  ∃ r c, separate n r ∧ separate n c ∧ ∀ i, i < n → B (r i) (c i)

def packing (B : Grid) :=
  if h : ∃ n, placement B n ∧ ∀ m, placement B m → m ≤ n then choose h else 0
end
end Rooks

/- RooksPieces -/
namespace Rooks
open Classical
noncomputable section
universe u v

abbrev Parcel.{l} := (A : Type l) × A

inductive Card where
  | low (x : Parcel.{0})
  | mid (x : Parcel.{1})
  | high (x : Parcel.{2})
  | top (x : Parcel.{3})
  | sky (A : Type 3)

structure Size.{l} where
  name : Type l → Card
  showAt : Parcel.{l} → Card

abbrev Size.dot (s : Size.{u}) {A : Type u} (x : A) := s.showAt ⟨A,x⟩

def small : Size.{0} := ⟨fun A => .mid ⟨Type,A⟩,.low⟩

def middle : Size.{1} := ⟨fun A => .high ⟨Type 1,A⟩,.mid⟩

def large : Size.{2} := ⟨fun A => .top ⟨Type 2,A⟩,.high⟩

def upper : Size.{3} := ⟨Card.sky,.top⟩

abbrev Check := Card → Card → Card → Prop

def same : Check := fun x y _ => x = y

def fixedCard (c : Card) : Check := fun x _ _ => x = c

def advance : Check := fun x y _ => ∃ n : Nat, x = small.dot n ∧ y = small.dot (n+1)

def typed (s : Size.{u}) : Check := fun x y _ =>
  ∃ r, x = s.showAt r ∧ y = s.name r.1

def product (s : Size.{u}) : Check := fun x y z =>
  ∃ A B, x = s.name A ∧ y = s.name B ∧ z = s.name (A × B)

def coupling (s : Size.{u}) : Check := fun x y z =>
  ∃ v w, x = s.showAt v ∧ y = s.showAt w ∧ z = s.dot (v.2,w.2)

def mappings (s : Size.{u}) : Check := fun x y z =>
  ∃ A B, x = s.name A ∧ y = s.name B ∧ z = s.name (A → B)

def evaluate (s : Size.{u}) : Check := fun x y z =>
  ∃ v w, y = s.showAt v ∧ z = s.showAt w ∧ ∃ f : v.1 → w.1, x = s.dot f ∧ f v.2 = w.2

def sequences (s : Size.{u}) : Check := fun x y _ =>
  ∃ A, x = s.name A ∧ y = s.name (List A)

def nilAt (s : Size.{u}) : Check := fun x y _ =>
  ∃ A, x = s.name A ∧ y = s.dot ([] : List A)

def insertAt (s : Size.{u}) : Check := fun x y z =>
  ∃ v, x = s.showAt v ∧ ∃ l : List v.1, y = s.dot l ∧ z = s.dot (v.2 :: l)

def collect (s : Size.{u}) (t : Size.{u+1}) : Check := fun x y _ =>
  ∃ v, x = s.showAt v ∧ y = t.dot v

def carryType (s : Size.{u}) (t : Size.{max u v}) : Check := fun x y _ =>
  ∃ A, x = s.name A ∧ y = t.name (ULift.{v} A)

def carryPoint (s : Size.{u}) (t : Size.{max u v}) : Check := fun x y _ =>
  ∃ r, x = s.showAt r ∧ y = t.dot (ULift.up.{v} r.2)

def tests (s : Size.{u}) :=
  [typed s,product s,coupling s,mappings s,evaluate s,sequences s,nilAt s,insertAt s]

def next (s : Size.{u}) (t : Size.{u+1}) :=
  [collect s t,fixedCard (t.name (Type u)),fixedCard (t.name Parcel.{u})]

def lifts.{i,j} (s : Size.{i}) (t : Size.{max i j}) :=
  [carryType.{i,j} s t,carryPoint.{i,j} s t]

def pieces :=
  [same,advance,fixedCard (small.name Nat),fixedCard (small.name Prop),
    fixedCard (small.name Bool),fixedCard (small.name Unit),fixedCard (small.dot (0 : Nat)),
    fixedCard (small.dot True),fixedCard (small.dot true),fixedCard (small.dot ())]

def checks := pieces ++ tests small ++ tests middle ++ tests large ++ tests upper ++
  next small middle ++ next middle large ++ next large upper ++
  lifts.{0,1} small middle ++ lifts.{0,2} small large ++ lifts.{0,3} small upper ++
  lifts.{1,2} middle large ++ lifts.{1,3} middle upper ++ lifts.{2,3} large upper
end
end Rooks

/- RooksGame -/
namespace Rooks
open Classical
noncomputable section

abbrev Table := Nat → Card

def push (x : Card) (h : Table) : Table
  | 0 => x
  | i+1 => h i

def start (i j : Nat) : Table := push (small.dot i) (fun _ => small.dot j)

inductive Game where
  | inspect (c : Check) (i j k : Nat)
  | choose (l r : Game)
  | place (g : Game)

def win : Game → Table → Prop
  | .inspect c i j k,h => c (h i) (h j) (h k)
  | .choose l r,h => ¬win l h ∨ ¬win r h
  | .place g,h => ∃ x, ¬win g (push x h)

def openings (m : Nat) :=
  checks.flatMap fun c => (List.range m).flatMap fun i =>
    (List.range m).flatMap fun j => (List.range m).map fun k => Game.inspect c i j k

def stock (m : Nat) : Nat → List Game
  | 0 => openings m
  | n+1 =>
    let g := stock m n
    g ++ g.flatMap (fun l => g.map (Game.choose l)) ++ (stock (m+1) n).map Game.place

def rounds := checks.length ^ 5

def challenges : List Grid := (stock 2 rounds).map fun g i j => win g (start i j)

def auction := packing (board challenges)
end
end Rooks

/- ColorRooks -/
namespace TreeColors

noncomputable def ninetyFifthEntry := Rooks.auction
end TreeColors

/- RooksStairs -/
namespace Rooks
open Classical
noncomputable section

/-- A point in the lowest occupied column bounds all undominated rows. -/
theorem firstColumn {g : Grid} (e : ∃ i j, g i j) :
    ∃ a b, g a b ∧ ∀ i j, g i j → b ≤ j := by
  obtain ⟨i,j,h⟩ := e
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    by_cases p : ∃ k l, l < j ∧ g k l
    · obtain ⟨k,l,u,v⟩ := p
      exact ih _ u k v
    exact ⟨i,j,h,fun k l q => Nat.le_of_not_gt (fun w => p ⟨k,l,w,q⟩)⟩

theorem boundedRows (g : Grid) : ∃ a, ∀ i j, frontier g i j → i < a := by
  by_cases h : ∃ i j, g i j
  · obtain ⟨a,b,e,w⟩ := firstColumn h
    refine ⟨a+1,?_⟩
    rintro i j ⟨u,v⟩
    by_cases t : a ≤ i
    · rw [← (v a b t (w _ _ u) e).1]
      exact Nat.lt_succ_self _
    omega
  exact ⟨0,fun i j v => False.elim (h ⟨_,_,v.1⟩)⟩

theorem finiteGrid (l : List Grid) : ∃ k, ∀ i j, board l i j → i < k := by
  induction l with
  | nil => exact ⟨0,by simp [board]⟩
  | cons g l ih =>
    obtain ⟨a,u⟩ := boundedRows g
    obtain ⟨b,v⟩ := ih
    refine ⟨max a b,?_⟩
    rintro i j ⟨f,t,w⟩
    rcases List.mem_cons.mp t with e|h
    · subst f
      exact Nat.lt_of_lt_of_le (u _ _ w) (Nat.le_max_left _ _)
    exact Nat.lt_of_lt_of_le (v _ _ ⟨_,h,w⟩) (Nat.le_max_right _ _)

theorem bounded (l : List Grid) : ∃ k, ∀ n, placement (board l) n → n ≤ k := by
  obtain ⟨k,h⟩ := finiteGrid l
  refine ⟨k,?_⟩
  rintro n ⟨r,c,u,_,s⟩
  have nodup : ((List.range n).map r).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
        fun i j p e => p (u _ _ (List.mem_range.mp i) (List.mem_range.mp j) e)))
  have sub : (List.range n).map r ⊆ List.range k := by
    intro j v
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp v
    exact List.mem_range.mpr (h _ _ (s _ (List.mem_range.mp m)))
  simpa only [List.length_map,List.length_range] using nodup.length_le_of_subset sub

theorem best (l : List Grid) :
    placement (board l) (packing (board l)) ∧
    ∀ m, placement (board l) m → m ≤ packing (board l) := by
  have z : placement (board l) 0 := ⟨id,id,by simp [separate]⟩
  obtain ⟨k,u⟩ := bounded l
  have e : ∃ n, placement (board l) n ∧ ∀ j, placement (board l) j → j ≤ n := by
    induction k with
    | zero => exact ⟨0,z,u⟩
    | succ k ih =>
      by_cases h : placement (board l) (k+1)
      · exact ⟨_,h,u⟩
      exact ih fun m b => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (u m b)
        (fun t => h (t ▸ b : placement (board l) k.succ)))
  rw [packing,dite_eq_left e]
  exact choose_spec e

theorem staircase {d : Nat} {g : Grid} {l : List Grid} (p : g ∈ l)
    (threshold : ∀ i j, g i j ↔ d ≤ i+j) :
    d+1 ≤ packing (board l) := by
  apply (best l).2
  refine ⟨id,fun i => d-i,fun _ _ _ _ h => h,?_,?_⟩
  · intro i j u v h
    dsimp only at h
    omega
  intro i h
  refine ⟨g,p,(threshold _ _).mpr (by simp; omega),?_⟩
  intro a b u v w
  have t := (threshold _ _).mp w
  simp only [id] at u v ⊢
  omega
end
end Rooks

/- RooksShows -/
namespace Rooks
open Classical
noncomputable section

structure Desk (I : Type 4) where
  width : Nat
  atRow : I → Table
variable {I : Type 4} {e : Desk I} {p q : I → Prop} {m n : Nat}

def names (e : Desk I) (x : I → Card) :=
  ∃ j, j < e.width ∧ ∀ i, e.atRow i j = x i

def shows (e : Desk I) (p : I → Prop) (n : Nat) :=
  ∃ g ∈ stock e.width n, ∀ i, win g (e.atRow i) ↔ p i

theorem shows.later (a : shows e p n) {r} (h : n ≤ r) : shows e p r := by
  induction h with
  | refl => exact a
  | step _ ih =>
    obtain ⟨g,b,d⟩ := ih
    exact ⟨g,by rw [stock]; exact List.mem_append_left _ (List.mem_append_left _ b),d⟩

theorem shows.change (a : shows e p n) (h : ∀ i, p i ↔ q i) : shows e q n := by
  obtain ⟨g,b,d⟩ := a
  exact ⟨g,b,fun i => (d i).trans (h i)⟩

theorem examine {c : Check} {x y z : I → Card} (t : c ∈ checks)
    (u : names e x) (v : names e y) (w : names e z) :
    shows e (fun i => c (x i) (y i) (z i)) 0 := by
  obtain ⟨a,h,r⟩ := u
  obtain ⟨b,j,s⟩ := v
  obtain ⟨d,k,l⟩ := w
  refine ⟨.inspect c a b d,?_,fun i => by rw [win,r,s,l]⟩
  rw [stock,openings]
  exact List.mem_flatMap.mpr ⟨c,t,List.mem_flatMap.mpr ⟨a,List.mem_range.mpr h,
    List.mem_flatMap.mpr ⟨b,List.mem_range.mpr j,List.mem_map.mpr ⟨d,List.mem_range.mpr k,rfl⟩⟩⟩⟩

theorem shows.offer (a : shows e p n) (b : shows e q n) :
    shows e (fun i => ¬ p i ∨ ¬ q i) (n+1) := by
  obtain ⟨g,u,r⟩ := a
  obtain ⟨f,v,s⟩ := b
  refine ⟨.choose g f,?_,fun i => by rw [win,r,s]⟩
  rw [stock]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨g,u,List.mem_map.mpr ⟨f,v,rfl⟩⟩))

theorem shows.flip (a : shows e p n) : shows e (fun i => ¬ p i) (n+1) :=
  (a.offer a).change fun _ => by simp

theorem shows.both (a : shows e p n) (b : shows e q m) :
    shows e (fun i => p i ∧ q i) (max n m+2) :=
  ((a.later (Nat.le_max_left n m) |>.offer (b.later (Nat.le_max_right n m))).flip).change
    fun _ => by simp

theorem shows.either (a : shows e p n) (b : shows e q m) :
    shows e (fun i => p i ∨ q i) (max n m+2) :=
  ((a.later (Nat.le_max_left n m)).flip.offer (b.later (Nat.le_max_right n m)).flip).change
    fun _ => by simp

theorem shows.iff (a : shows e p n) (b : shows e q m) :
    shows e (fun i => p i ↔ q i) (max n m+5) :=
  (((a.both b).either (a.flip.both b.flip)).later (by omega)).change fun i => by
    by_cases h : p i <;> simp [h]
end
end Rooks

/- RooksBind -/
namespace Rooks
open Classical
noncomputable section
variable {I : Type 4} {e : Desk I} {p q : I → Prop} {x y z : I → Card} {n m : Nat}

def Desk.add (e : Desk I) (x : I → Card) : Desk I := ⟨e.width+1,fun i => push (x i) (e.atRow i)⟩

def Desk.more (e : Desk I) : Desk (I × Card) := ⟨e.width+1,fun i => push i.2 (e.atRow i.1)⟩

theorem names.keep (u : names e x) {z} : names (e.add z) x := by
  obtain ⟨j,r,h⟩ := u
  exact ⟨j+1,Nat.succ_lt_succ r,h⟩

theorem names.still (u : names e x) : names e.more (fun i => x i.1) := by
  obtain ⟨j,r,h⟩ := u
  exact ⟨j+1,Nat.succ_lt_succ r,fun i => h i.1⟩

theorem Desk.focus (e : Desk I) (x : I → Card) : names (e.add x) x :=
  ⟨0,Nat.succ_pos _,fun _ => rfl⟩

theorem Desk.top (e : Desk I) : names e.more Prod.snd :=
  ⟨0,Nat.succ_pos _,fun _ => rfl⟩

theorem Desk.ask {t : I × Card → Prop} (a : shows e.more t n) :
    shows e (fun i => ∃ c, t (i,c)) (n+2) := by
  obtain ⟨g,b,d⟩ := a.flip
  refine ⟨.place g,?_,fun i => ?_⟩
  · rw [stock]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨g,b,rfl⟩)
  · rw [win]
    exact exists_congr fun c => (not_congr (d (i,c))).trans (by simp)

theorem Desk.restrict {t : I × Card → Prop}
    (a : shows e.more t n) (b : shows (e.add x) p m)
    (unique : ∀ i c, t (i,c) ↔ c = x i) : shows e p (max n m + 4) := by
  obtain ⟨g,b,d⟩ := b
  have r : shows e.more (fun i => win g (e.more.atRow i)) m := ⟨g,b,fun _ => Iff.rfl⟩
  apply (Desk.ask (a.both r)).change
  intro i
  constructor
  · rintro ⟨c,u,v⟩
    replace u := (unique i c).mp u
    subst c
    exact (d i).mp v
  · exact fun h => ⟨_,(unique i _).mpr rfl,(d i).mpr h⟩

def gives (e : Desk I) (x : I → Card) (n : Nat) :=
  shows e.more (fun i => i.2 = x i.1) n

theorem gives.bind (a : gives e x n) (b : shows (e.add x) p m) : shows e p (max n m+4) :=
  Desk.restrict a b (fun _ _ => Iff.rfl)
end
end Rooks

/- RooksCalc -/
namespace Rooks
open Classical
noncomputable section
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

def access (e : Desk I) (f : Desk J) (a : J → I) :=
  ∀ ⦃t⦄, names e t → names f (fun j => t (a j))

theorem access.here (e : Desk I) : access e e id := fun _ h => h

theorem access.comb {g : Desk K} {b : K → J} (r : access e f a) (s : access f g b) :
    access e g (fun j => a (b j)) := fun _ u => s (r u)

theorem access.keep (r : access e f a) {w : J → Card} : access e (f.add w) a :=
  fun _ h => (r h).keep

theorem access.still (r : access e f a) : access e f.more (fun j => a j.1) :=
  fun _ h => (r h).still

def calcAt (e : Desk I) (x : I → Card) (n : Nat) :=
  ∀ ⦃J : Type 4⦄ ⦃f : Desk J⦄ ⦃a : J → I⦄, access e f a →
    ∀ ⦃z⦄, names f z → shows f (fun j => z j = x (a j)) n

def query (e : Desk I) (p : I → Prop) (n : Nat) :=
  ∀ ⦃J : Type 4⦄ ⦃f : Desk J⦄ ⦃a : J → I⦄, access e f a → shows f (fun j => p (a j)) n

theorem calcAt.value (r : calcAt e x n) : gives e x n :=
  r (access.here e).still e.top

theorem calcAt.pull (r : calcAt e x n) (b : access e f a) :
    calcAt f (fun j => x (a j)) n := fun _ _ _ d => r (b.comb d)

theorem calcAt.later (r : calcAt e x n) {m} (h : n ≤ m) : calcAt e x m :=
  fun _ _ _ b _ z => (r b z).later h

theorem query.later (r : query e p n) {m} (h : n ≤ m) : query e p m :=
  fun _ _ _ b => (r b).later h

theorem query.pull (r : query e p n) (b : access e f a) :
    query f (fun j => p (a j)) n := fun _ _ _ d => r (b.comb d)

theorem query.change (r : query e p n) (v : ∀ i, p i ↔ q i) : query e q n :=
  fun _ _ _ b => (r b).change fun _ => v _

theorem query.both (r : query e p n) (s : query e q m) :
    query e (fun i => p i ∧ q i) (max n m+2) := fun _ _ _ b => (r b).both (s b)

theorem query.either (r : query e p n) (s : query e q m) :
    query e (fun i => p i ∨ q i) (max n m+2) := fun _ _ _ b => (r b).either (s b)

theorem query.iff (r : query e p n) (s : query e q m) :
    query e (fun i => p i ↔ q i) (max n m+5) := fun _ _ _ b => (r b).iff (s b)

theorem query.flip (r : query e p n) : query e (fun i => ¬ p i) (n+1) :=
  fun _ _ _ b => (r b).flip

theorem same_mem : same ∈ checks := by
  simp only [checks,List.mem_append,pieces,List.mem_cons,true_or]

theorem names.read (r : names e x) : calcAt e x 0 :=
  fun _ _ _ h _ v => examine same_mem v (h r) v

theorem calcAt.eq (r : calcAt e x n) (s : calcAt e y m) :
    query e (fun i => x i = y i) (max n m+4) := by
  intro J f a h
  exact (r.pull h).value.bind (s h.keep (f.focus _))

theorem known {c} (h : fixedCard c ∈ checks) (e : Desk I) :
    calcAt e (fun _ => c) 0 :=
  fun _ _ _ _ _ z => examine h z z z
end
end Rooks

/- RooksRules -/
namespace Rooks
open Classical
noncomputable section
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

theorem query.showNow (r : query e p n) : shows e p n :=
  r (access.here e)

theorem calcAt.rel {c} (t : c ∈ checks) (r : calcAt e x n) (s : calcAt e y m) (u : calcAt e z k) :
    query e (fun i => c (x i) (y i) (z i)) (max n (max m k) + 12) := by
  intro J f a b
  apply shows.later
  · exact (r.pull b).value.bind ((s.pull b.keep).value.bind ((u.pull b.keep.keep).value.bind
      (examine t (Desk.focus _ _).keep.keep (Desk.focus _ _).keep (Desk.focus _ _))))
  omega

theorem calcAt.transform {c} (r : calcAt e x n) (t : c ∈ checks)
    (u : ∀ i w, c (x i) w w ↔ w = y i) : calcAt e y (n+12) := by
  intro J f a b w v
  exact ((calcAt.rel t (r.pull b) v.read v.read).showNow.change
    (fun j => u (a j) (w j))).later (by omega)

theorem calcAt.reverse {c} (r : calcAt e x n) (t : c ∈ checks)
    (u : ∀ i w, c w (x i) w ↔ w = y i) : calcAt e y (n+12) := by
  intro J f a b w v
  exact ((calcAt.rel t v.read (r.pull b) v.read).showNow.change
    (fun j => u (a j) (w j))).later (by omega)

theorem calcAt.combine {c} (r : calcAt e x n) (s : calcAt e y m) (t : c ∈ checks)
    (u : ∀ i w, c (x i) (y i) w ↔ w = z i) : calcAt e z (max n m+12) := by
  intro J f a b w v
  exact ((calcAt.rel t (r.pull b) (s.pull b) v.read).showNow.change
    (fun j => u (a j) (w j))).later (by omega)
end
end Rooks

/- RooksMem -/
namespace Rooks
open Classical
noncomputable section
universe u v

structure Sound (s : Size.{u}) : Prop where
  mark : ∀ {A B}, s.name A = s.name B → A = B
  see : ∀ {v w}, s.showAt v = s.showAt w → v = w
  ok : ∀ {p}, p ∈ tests s → p ∈ checks
variable {s : Size.{u}} {t : Size.{max u v}}

theorem Sound.one (h : Sound s) {A : Type u} {v w : A} (e : s.dot v = s.dot w) :
    v = w := eq_of_heq (Sigma.mk.inj (h.see e)).2

theorem inSmall : Sound small := by
  refine ⟨fun e => eq_of_heq (Sigma.mk.inj (Card.mid.inj e)).2,
    fun e => Card.low.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem inMiddle : Sound middle := by
  refine ⟨fun e => eq_of_heq (Sigma.mk.inj (Card.high.inj e)).2,
    fun e => Card.mid.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem inLarge : Sound large := by
  refine ⟨fun e => eq_of_heq (Sigma.mk.inj (Card.top.inj e)).2,
    fun e => Card.high.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem inUpper : Sound upper := by
  refine ⟨fun e => Card.sky.inj e,fun e => Card.top.inj e,fun m => ?_⟩
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem fromPieces {p} (m : p ∈ pieces) : p ∈ checks := by
  simp only [checks,List.mem_append,m,true_or]

def liftOK (s : Size.{u}) (t : Size.{max u v}) :=
  ∀ ⦃p⦄, p ∈ lifts.{u,v} s t → p ∈ checks

theorem up02 : liftOK.{0,2} small large := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up03 : liftOK.{0,3} small upper := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up12 : liftOK.{1,2} middle large := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up13 : liftOK.{1,3} middle upper := by
  intro c m
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem up23 : liftOK.{2,3} large upper := by
  intro c m
  simp only [checks,List.mem_append,m,or_true]

theorem more0 {q} (m : q ∈ next small middle) : q ∈ checks := by
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem more1 {q} (m : q ∈ next middle large) : q ∈ checks := by
  simp only [checks,List.mem_append,m,true_or,or_true]

theorem more2 {q} (m : q ∈ next large upper) : q ∈ checks := by
  simp only [checks,List.mem_append,m,true_or,or_true]
end
end Rooks

/- RooksView -/
namespace Rooks
open Classical
noncomputable section
universe u v
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}
variable {s : Size.{u}} {t : Size.{max u v}} {A B : I → Type u}
    {r : ∀ i, A i} {w : ∀ i, B i}

abbrev label (e : Desk I) (s : Size.{u}) (A : I → Type u) (n : Nat) :=
  calcAt e (fun i => s.name (A i)) n

abbrev item (e : Desk I) (s : Size.{u}) {A : I → Type u} (x : ∀ i, A i) (n : Nat) :=
  calcAt e (fun i => s.dot (x i)) n

theorem item.test (h : Sound s) {b : ∀ i, A i} (u : item e s r n) (v : item e s b m) :
    query e (fun i => r i = b i) (max n m+4) :=
  (calcAt.eq u v).change fun _ => ⟨fun l => h.one l,congrArg _⟩

theorem item.see (h : Sound s) (u : item e s r n) : label e s A (n+12) := by
  apply calcAt.transform u (h.ok (show typed s ∈ _ from by simp [tests]))
  intro i v
  constructor
  · rintro ⟨a,b,c⟩
    rw [← h.see b] at c
    exact c
  exact fun c => ⟨⟨_,r i⟩,rfl,c⟩

theorem label.isType (h : Sound s) (u : label e s A n) (b : calcAt e x m) :
    query e (fun i => ∃ y : A i, x i = s.dot y) (max n m+12) := by
  apply query.later
  · apply (calcAt.rel (h.ok (show typed s ∈ _ from by simp [tests])) b u b).change
    intro i
    constructor
    · rintro ⟨⟨a,y⟩,c,d⟩
      have l : A i = a := h.mark d
      subst a
      exact ⟨y,c⟩
    rintro ⟨y,c⟩
    exact ⟨⟨_,y⟩,c,rfl⟩
  omega

theorem label.prod (h : Sound s) (u : label e s A n) (v : label e s B m) :
    label e s (fun i => A i × B i) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show product s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,b,l,r,g⟩
    rw [← h.mark l,← h.mark r] at g
    exact g
  exact fun c => ⟨_,_,rfl,rfl,c⟩

theorem label.map (h : Sound s) (u : label e s A n) (v : label e s B m) :
    label e s (fun i => A i → B i) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show mappings s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,b,l,r,g⟩
    rw [← h.mark l,← h.mark r] at g
    exact g
  exact fun c => ⟨_,_,rfl,rfl,c⟩

theorem label.list (h : Sound s) (u : label e s A n) :
    label e s (fun i => List (A i)) (n+12) := by
  apply calcAt.transform u (h.ok (show sequences s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,l,g⟩
    rw [← h.mark l] at g
    exact g
  exact fun c => ⟨_,rfl,c⟩

theorem label.empty (h : Sound s) (u : label e s A n) :
    item e s (fun i => ([] : List (A i))) (n+12) := by
  apply calcAt.transform u (h.ok (show nilAt s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,l,g⟩
    rw [← h.mark l] at g
    exact g
  exact fun c => ⟨_,rfl,c⟩
end
end Rooks

/- RooksData -/
namespace Rooks
open Classical
noncomputable section
universe u v
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}
variable {s : Size.{u}} {t : Size.{max u v}} {A B : I → Type u}
    {r : ∀ i, A i} {w : ∀ i, B i}

theorem item.pair (h : Sound s) (u : item e s r n) (v : item e s w m) :
    item e s (fun i => (r i,w i)) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show coupling s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,b,l,d,g⟩
    rw [← h.see l,← h.see d] at g
    exact g
  exact fun c => ⟨⟨_,r i⟩,⟨_,w i⟩,rfl,rfl,c⟩

theorem item.cons (h : Sound s) {l : ∀ i, List (A i)} (u : item e s r n) (v : item e s l m) :
    item e s (fun i => r i :: l i) (max n m+12) := by
  apply calcAt.combine u v (h.ok (show insertAt s ∈ _ from by simp [tests]))
  intro i z
  constructor
  · rintro ⟨a,d,g⟩
    rw [← h.see d] at g
    obtain ⟨b,d,c⟩ := g
    rw [← h.one d] at c
    exact c
  exact fun c => ⟨⟨_,r i⟩,rfl,l i,rfl,c⟩

theorem item.apply (h : Sound s) {g : ∀ i, A i → B i}
    (u : item e s g n) (v : item e s r m) (b : label e s B k) :
    item e s (fun i => g i (r i)) (max (max n m) k+14) := by
  intro J f a d z l
  have c := label.isType h (calcAt.pull b d) l.read
  have q := calcAt.rel (h.ok (show evaluate s ∈ _ from by simp [tests]))
    (calcAt.pull u d) (calcAt.pull v d) l.read
  apply ((c.both q).showNow.later (by omega)).change
  intro j
  constructor
  · rintro ⟨⟨w,o⟩,v₁,v₂,t,y,p⟩
    rw [o] at y
    rw [← h.see t,← h.see y] at p
    obtain ⟨g',e',s'⟩ := p
    rw [← h.one e'] at s'
    exact o.trans (congrArg _ s'.symm)
  · intro l
    exact ⟨⟨_,l⟩,⟨_,r (a j)⟩,⟨_,g (a j) (r (a j))⟩,rfl,l,g (a j),rfl,rfl⟩

theorem label.up (h : Sound s) (a : liftOK.{u,v} s t)
    (d : label e s A n) : label e t (fun i => ULift.{v} (A i)) (n+12) := by
  apply calcAt.transform d (a (show carryType.{u,v} s t ∈ _ from by simp [lifts]))
  intro i z
  constructor
  · rintro ⟨j,c,m⟩
    rw [← h.mark c] at m
    exact m
  exact fun c => ⟨_,rfl,c⟩

theorem item.up (h : Sound s) (a : liftOK.{u,v} s t)
    (d : item e s r n) : item e t (fun i => ULift.up.{v} (r i)) (n+12) := by
  apply calcAt.transform d (a (show carryPoint.{u,v} s t ∈ _ from by simp [lifts]))
  intro i z
  constructor
  · rintro ⟨j,c,m⟩
    rw [← h.see c] at m
    exact m
  exact fun c => ⟨⟨_,r i⟩,rfl,c⟩

theorem item.down (h : Sound s) (b : Sound t) (a : liftOK.{u,v} s t)
    (d : item e t (fun i => ULift.up.{v} (r i)) n) (l : label e s A m) :
    item e s r (max n m+14) := by
  intro J f a' e' z w'
  have c := label.isType h (calcAt.pull l e') w'.read
  have q := calcAt.rel (a (show carryPoint.{u,v} s t ∈ _ from by simp [lifts]))
    w'.read (calcAt.pull d e') w'.read
  apply ((c.both q).showNow.later (by omega)).change
  intro j
  constructor
  · rintro ⟨⟨w,o⟩,v',t',y⟩
    rw [o] at t'
    rw [← h.see t'] at y
    have e : r (a' j) = w := congrArg ULift.down (b.one y)
    exact o.trans (congrArg _ e.symm)
  · intro l
    exact ⟨⟨_,l⟩,⟨_,r (a' j)⟩,l,rfl⟩
end
end Rooks

/- RooksJudge -/
namespace Rooks
open Classical
noncomputable section
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

theorem label.pull {A : I → Type 3} (h : label e upper A n) (r : access e f a) :
    label f upper (fun j => A (a j)) n := calcAt.pull (a:=a) h r
variable {A : I → Type 3} {P : ∀ i, A i → Prop}

def Desk.over (e : Desk I) (A : I → Type 3) : Desk (Sigma A) :=
  ⟨e.width+1,fun j => push (upper.dot j.2) (e.atRow j.1)⟩

theorem Desk.point (e : Desk I) (A : I → Type 3) :
    item (e.over A) upper (fun v => v.2) 0 :=
  names.read ⟨0,Nat.succ_pos _,fun _ => rfl⟩

theorem Desk.overOld (e : Desk I) (A : I → Type 3) :
    access e (e.over A) Sigma.fst := by
  rintro t ⟨j,b,d⟩
  exact ⟨j+1,Nat.succ_lt_succ b,fun i => d i.1⟩

theorem access.over (u : access e f a) (A : I → Type 3) :
    access (e.over A) (f.over (fun j => A (a j))) (fun t => ⟨a t.1,t.2⟩) := by
  rintro t ⟨j,b,d⟩
  cases j with
  | zero => exact ⟨0,Nat.succ_pos _,fun i => d ⟨a i.1,i.2⟩⟩
  | succ j =>
    have m : j < e.width := Nat.lt_of_succ_lt_succ b
    let w : I → Card := fun i => e.atRow i j
    obtain ⟨k,r,s⟩ := u (t:=w) ⟨j,m,fun _ => rfl⟩
    exact ⟨k+1,Nat.succ_lt_succ r,fun i => (s i.1).trans (d ⟨a i.1,i.2⟩)⟩

theorem shows.some (h : label e upper A n) (u : shows (e.over A) (fun t => P t.1 t.2) m) :
    shows e (fun i => ∃ v, P i v) (max n m + 16) := by
  have a := label.isType inUpper (label.pull h (access.here e).still) e.top.read
  obtain ⟨g,r,b⟩ := u
  have z : shows e.more (fun i => win g (e.more.atRow i)) m := ⟨g,r,fun _ => Iff.rfl⟩
  apply ((Desk.ask (a.showNow.both z)).later (by omega)).change
  intro i
  constructor
  · rintro ⟨c,⟨y,d⟩,l⟩
    change A i at y
    change c = upper.dot y at d
    subst c
    exact ⟨y,(b ⟨i,y⟩).mp l⟩
  rintro ⟨y,d⟩
  exact ⟨_,⟨y,rfl⟩,(b ⟨i,y⟩).mpr d⟩

theorem query.some (h : label e upper A n) (u : query (e.over A) (fun t => P t.1 t.2) m) :
    query e (fun i => ∃ v, P i v) (max n m + 16) := by
  intro J f a d
  exact shows.some (P:=fun j => P (a j)) (label.pull h d) (u (d.over A))

theorem query.all (h : label e upper A n) (u : query (e.over A) (fun t => P t.1 t.2) m) :
    query e (fun i => ∀ v, P i v) (max n m + 18) :=
  (((query.some (P:=fun i v => ¬ P i v) h u.flip).flip).later (by omega)).change
    fun _ => by simp

theorem item.byGraph (h : label e upper A n) {r : ∀ i, A i}
    (u : query (e.over A) (fun t => t.2 = r t.1) m) :
    item e upper r (max n m+22) := by
  intro J f a d z l
  have r' := calcAt.pull h d
  have p := shows.some (P:=fun j y => y = r (a j) ∧ z j = upper.dot y)
    r' (((u.pull (d.over A)).both (calcAt.eq
      (calcAt.pull l.read (f.overOld _)) (f.point _))).showNow)
  apply (p.later (by omega)).change
  intro j
  simp
end
end Rooks

/- RooksExtract -/
namespace Rooks
open Classical
noncomputable section
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}
variable {A B : I → Type 3}

theorem item.pull {r : ∀ i, A i} (h : item e upper r n) (u : access e f a) :
    item f upper (fun j => r (a j)) n := calcAt.pull (a:=a) h u

theorem item.left {v : ∀ i, A i × B i} (r : item e upper v k)
    (b : label e upper A n) (c : label e upper B m) :
    item e upper (fun i => (v i).1) (max (max n m) k+54) := by
  apply calcAt.later
  · apply item.byGraph b
    have ea := e.overOld A
    let f := e.over A
    let C := fun i : Sigma A => B i.1
    have eb := f.overOld C
    have d := item.pair inUpper (item.pull (e.point A) eb) (f.point C)
    have s := item.test inUpper d (item.pull r (ea.comb eb))
    apply (query.some (P:=fun (j : Sigma A) t => (j.2,t) = v j.1)
      (label.pull c ea) s).change
    intro j
    constructor
    · rintro ⟨_,h⟩
      exact congrArg Prod.fst h
    exact fun h => ⟨(v j.1).2,Prod.ext h rfl⟩
  omega

theorem item.right {v : ∀ i, A i × B i} (r : item e upper v k)
    (b : label e upper A n) (c : label e upper B m) :
    item e upper (fun i => (v i).2) (max (max n m) k+54) := by
  apply calcAt.later
  · apply item.byGraph c
    have ea := e.overOld B
    let f := e.over B
    let C := fun i : Sigma B => A i.1
    have eb := f.overOld C
    have d := item.pair inUpper (f.point C) (item.pull (e.point B) eb)
    have s := item.test inUpper d (item.pull r (ea.comb eb))
    apply (query.some (P:=fun (j : Sigma B) t => (t,j.2) = v j.1)
      (label.pull b ea) s).change
    intro j
    constructor
    · rintro ⟨_,h⟩
      exact congrArg Prod.snd h
    exact fun h => ⟨(v j.1).1,Prod.ext rfl h⟩
  omega

theorem item.lambda {g : ∀ i, A i → B i} (b : label e upper A n) (c : label e upper B m)
    (d : item (e.over A) upper (fun i => g i.1 i.2) k) :
    item e upper g (max (max n m) k+60) := by
  apply calcAt.later
  · apply item.byGraph (label.map inUpper b c)
    let F := fun i => A i → B i
    let f := e.over F
    let C := fun i : Sigma F => A i.1
    have ea := e.overOld F
    have eb := f.overOld C
    have v := item.apply inUpper (item.pull (e.point F) eb) (f.point C)
      (label.pull c (ea.comb eb))
    have x := item.pull d (ea.over A)
    have s := item.test inUpper v x
    apply (query.all (P:=fun (j : Sigma F) t => j.2 t = g j.1 t)
      (label.pull b ea) s).change
    exact fun _ => ⟨fun h => funext h,fun h => congrFun h⟩
  omega
end
end Rooks

/- RooksParcel -/
namespace Rooks
open Classical
noncomputable section
universe u v
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}
variable {s : Size.{u}} {t : Size.{max u v}} {A B : I → Type u}
    {r : ∀ i, A i} {w : ∀ i, B i}

theorem parcel {d : Size.{u+1}} (a : collect s d ∈ checks)
    (h : Sound s) {v : I → Parcel.{u}} (r : calcAt e (fun i => s.showAt (v i)) n) :
    item e d v (n+12) := by
  apply calcAt.transform r a
  intro i w
  constructor
  · rintro ⟨p,b,c⟩
    rw [← h.see b] at c
    exact c
  exact fun g => ⟨v i,rfl,g⟩

theorem unpack {d : Size.{u+1}} (a : collect s d ∈ checks)
    (h : Sound d) {v : I → Parcel.{u}} (r : item e d v n) :
    calcAt e (fun i => s.showAt (v i)) (n+12) := by
  apply calcAt.reverse r a
  intro i w
  constructor
  · rintro ⟨p,b,c⟩
    rw [← h.one c] at b
    exact b
  exact fun g => ⟨v i,g,rfl⟩

theorem topParcel {v : I → Parcel.{2}} (r : calcAt e (fun i => large.showAt (v i)) n) :
    item e upper v (n+12) := parcel (more2 (by simp [next])) inLarge r

theorem openTop {v : I → Parcel.{2}} (r : item e upper v n) :
    calcAt e (fun i => large.showAt (v i)) (n+12) :=
  unpack (more2 (by simp [next])) inUpper r

theorem topSpace {v : I → Parcel.{2}} (r : item e upper v n) :
    item e upper (fun i => (v i).1) (n+24) :=
  item.see inLarge (A:=fun i => (v i).1) (r:=fun i => (v i).2) (openTop r)

theorem readMap {f g l : I → Parcel.{2}}
    (u : item e upper f n) (v : item e upper g m) (w : item e upper l k) :
    query e (fun i => ∃ d : (g i).1 → (l i).1, f i = ⟨_,d⟩ ∧ d (g i).2 = (l i).2)
      (max n (max m k)+24) := by
  apply query.later
  · apply (calcAt.rel (inLarge.ok (show evaluate large ∈ _ from by simp [tests]))
      (openTop u) (openTop v) (openTop w)).change
    intro i
    constructor
    · rintro ⟨a,b,c,d,p⟩
      rw [← inLarge.see c,← inLarge.see d] at p
      obtain ⟨t,e,z⟩ := p
      exact ⟨t,inLarge.see e,z⟩
    rintro ⟨t,b,d⟩
    exact ⟨g i,l i,rfl,rfl,t,congrArg _ b,d⟩
  omega

theorem readList {g l r : I → Parcel.{2}}
    (u : item e upper g n) (v : item e upper l m) (w : item e upper r k) :
    query e (fun i => ∃ a : List (g i).1, l i = ⟨_,a⟩ ∧ r i = ⟨_,(g i).2 :: a⟩)
      (max n (max m k)+24) := by
  apply query.later
  · apply (calcAt.rel (inLarge.ok (show insertAt large ∈ _ from by simp [tests]))
      (openTop u) (openTop v) (openTop w)).change
    intro i
    constructor
    · rintro ⟨a,c,p⟩
      rw [← inLarge.see c] at p
      obtain ⟨t,e,z⟩ := p
      exact ⟨t,inLarge.see e,inLarge.see z⟩
    rintro ⟨t,b,d⟩
    exact ⟨g i,rfl,t,congrArg _ b,congrArg _ d⟩
  omega
end
end Rooks

/- RooksKnown -/
namespace Rooks
open Classical
noncomputable section
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}
section
variable (e : Desk I)

theorem baseNat : label e small (fun _ => Nat) 0 :=
  known (fromPieces (show fixedCard (small.name Nat) ∈ _ from by simp [pieces])) e

theorem highNat : label e upper (fun _ => ULift.{3} Nat) 12 :=
  label.up inSmall up03 (baseNat e)

theorem baseProp : label e small (fun _ => Prop) 0 :=
  known (fromPieces (show fixedCard (small.name Prop) ∈ _ from by simp [pieces])) e

theorem highProp : label e upper (fun _ => ULift.{3} Prop) 12 :=
  label.up inSmall up03 (baseProp e)

theorem baseBool : label e small (fun _ => Bool) 0 :=
  known (fromPieces (show fixedCard (small.name Bool) ∈ _ from by simp [pieces])) e

theorem highBool : label e upper (fun _ => ULift.{3} Bool) 12 :=
  label.up inSmall up03 (baseBool e)

theorem baseUnit : label e small (fun _ => Unit) 0 :=
  known (fromPieces (show fixedCard (small.name Unit) ∈ _ from by simp [pieces])) e

theorem highUnit : label e upper (fun _ => ULift.{3} Unit) 12 :=
  label.up inSmall up03 (baseUnit e)

theorem baseZero : item e small (fun _ => (0 : Nat)) 0 :=
  known (fromPieces (show fixedCard (small.dot (0 : Nat)) ∈ _ from by simp [pieces])) e

theorem highZero : item e upper (fun _ => ULift.up.{3} (0 : Nat)) 12 :=
  item.up inSmall up03 (baseZero e)

theorem baseFlag : item e small (fun _ => True) 0 :=
  known (fromPieces (show fixedCard (small.dot True) ∈ _ from by simp [pieces])) e

theorem highFlag : item e upper (fun _ => ULift.up.{3} True) 12 :=
  item.up inSmall up03 (baseFlag e)

theorem baseBit : item e small (fun _ => true) 0 :=
  known (fromPieces (show fixedCard (small.dot true) ∈ _ from by simp [pieces])) e

theorem highBit : item e upper (fun _ => ULift.up.{3} true) 12 :=
  item.up inSmall up03 (baseBit e)

theorem baseUnitValue : item e small (fun _ => ()) 0 :=
  known (fromPieces (show fixedCard (small.dot ()) ∈ _ from by simp [pieces])) e

theorem highUnitValue : item e upper (fun _ => ULift.up.{3} ()) 12 :=
  item.up inSmall up03 (baseUnitValue e)

theorem baseSpace0 : label e middle (fun _ => Type 0) 0 :=
  known (more0 (show fixedCard (middle.name (Type 0)) ∈ _ from by simp [next])) e

theorem basePoint0 : label e middle (fun _ => Parcel.{0}) 0 :=
  known (more0 (show fixedCard (middle.name (Parcel.{0})) ∈ _ from by simp [next])) e

theorem baseSpace1 : label e large (fun _ => Type 1) 0 :=
  known (more1 (show fixedCard (large.name (Type 1)) ∈ _ from by simp [next])) e

theorem basePoint1 : label e large (fun _ => Parcel.{1}) 0 :=
  known (more1 (show fixedCard (large.name (Parcel.{1})) ∈ _ from by simp [next])) e

theorem baseSpace2 : label e upper (fun _ => Type 2) 0 :=
  known (more2 (show fixedCard (upper.name (Type 2)) ∈ _ from by simp [next])) e

theorem basePoint2 : label e upper (fun _ => Parcel.{2}) 0 :=
  known (more2 (show fixedCard (upper.name (Parcel.{2})) ∈ _ from by simp [next])) e
end

theorem advanceOne {j : I → Nat} (r : item e small j n) :
    item e small (fun i => j i+1) (n+12) := by
  apply calcAt.transform r (fromPieces (show advance ∈ _ from by simp [pieces]))
  intro i z
  constructor
  · rintro ⟨k,b,c⟩
    rw [← inSmall.one b] at c
    exact c
  exact fun g => ⟨j i,rfl,g⟩

theorem truth {u : I → ULift.{3} Prop} (r : item e upper u n) :
    query e (fun i => (u i).down) (max n 12+4) := by
  apply (item.test inUpper r (highFlag e)).change
  intro i
  exact ⟨fun h => by rw [h]; exact True.intro,
    fun h => ULift.ext (propext ⟨fun _ => trivial,fun _ => h⟩)⟩

theorem query.toFlag (d : query e p n) :
    item e upper (fun i => ULift.up.{3} (p i)) (n+43) := by
  apply calcAt.later
  · apply item.byGraph (highProp e)
    apply ((truth (e.point _)).iff (d.pull (e.overOld _))).change
    intro i
    exact ⟨fun h => ULift.ext (propext h),fun h => by rw [h]⟩
  omega

theorem highFalse (e : Desk I) : item e upper (fun _ => ULift.up.{3} false) 39 := by
  refine calcAt.later (item.byGraph (m:=17) (highBool e) ?_) ?_
  · apply (item.test inUpper (e.point _) (highBit _)).flip.change
    intro j
    cases j with
    | mk i w =>
      cases w with
      | up w => cases w <;> simp
  decide
end
end Rooks

/- RooksShapes -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

def price : Jack → Nat
  | .tensor a b | .map a b => max (price a) (price b) + 12
  | .bus a => price a + 12
  | _ => 12

theorem chart {Y : I → Type 2} (r : label e large Y 0) (a : Jack) :
    label e upper (fun i => port (Y i) a) (price a) := by
  induction a with
  | unit => exact highUnit e
  | flag => exact highProp e
  | bit => exact highBool e
  | time => exact highNat e
  | free => exact label.up inLarge up23 r
  | domain => exact label.up inMiddle up13 (baseSpace0 e)
  | small => exact label.up inMiddle up13 (basePoint0 e)
  | family => exact label.up inLarge up23 (baseSpace1 e)
  | member => exact label.up inLarge up23 (basePoint1 e)
  | space => exact calcAt.later (baseSpace2 e) (by decide)
  | point => exact calcAt.later (basePoint2 e) (by decide)
  | tensor _ _ u v => exact label.prod inUpper u v
  | map _ _ u v => exact label.map inUpper u v
  | bus _ u => exact label.list inUpper u

def runs (b : Box) (n : Nat) :=
  ∀ ⦃I : Type 4⦄ (e : Desk I) (Y : I → Type 2) (x : ∀ i, port (Y i) b.src),
    label e large Y 0 → item e upper x 0 → item e upper (fun i => b.act (Y i) (x i)) n

theorem runs.atValue {b} (r : runs b n) {Y : I → Type 2} (v : ∀ i, port (Y i) b.src)
    (h : label e large Y 0) (l : item e upper v m) :
    item e upper (fun i => b.act (Y i) (v i)) (max m n + 4) := by
  intro J f a d z u
  apply (calcAt.value (item.pull l d)).bind
  let p := fun j => upper.dot (v (a j))
  exact (r (f.add p) (fun j => Y (a j)) (fun j => v (a j)) (calcAt.pull (a:=a) h d.keep)
    (f.focus p).read) (access.here _) u.keep

theorem runs.later {b} (r : runs b n) (h : n ≤ m) : runs b m := by
  intro I e Y x l v
  exact calcAt.later (r e Y x l v) h

structure works (b : Box) (n : Nat) : Prop where
  src : price b.src ≤ n
  dst : price b.dst ≤ n
  go : runs b n

theorem works.later {b} (r : works b n) (h : n ≤ m) : works b m :=
  ⟨Nat.le_trans r.src h,Nat.le_trans r.dst h,r.go.later h⟩
end
end Rooks

/- RooksSources -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem basic_onBit : works Harmonics.onBit 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highBit e
  decide

theorem basic_offBit : works Harmonics.offBit 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highFalse e
  decide

theorem basic_onFlag : works Harmonics.onFlag 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highFlag e
  decide

theorem basic_nor : works Harmonics.nor 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact query.toFlag ((truth (item.left r (highProp e) (highProp e))).either
      (truth (item.right r (highProp e) (highProp e)))).flip
  decide

theorem basic_start : works Harmonics.start 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact highZero e
  decide

theorem basic_tick : works Harmonics.tick 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact item.up inSmall up03 (advanceOne (item.down inSmall inUpper up03
      (r:=fun i => (x i).down) r (baseNat e)))
  decide

theorem basic_smallOf : works Harmonics.smallOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact item.up inMiddle up13 (item.see inSmall (A:=fun i => (x i).down.1)
      (r:=fun i => (x i).down.2) (unpack (more0 (by simp [next])) inMiddle
      (item.down inMiddle inUpper up13 (r:=fun i => (x i).down) r (basePoint0 e))))
  decide

theorem basic_memberOf : works Harmonics.memberOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact item.up inLarge up23 (item.see inMiddle (A:=fun i => (x i).down.1)
      (r:=fun i => (x i).down.2) (unpack (more1 (by simp [next])) inLarge
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r (basePoint1 e))))
  decide

theorem basic_spaceOf : works Harmonics.spaceOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topSpace r
  decide
end
end Rooks

/- RooksChannels -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem basic_clockIn : works Harmonics.clockIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embed (x i).down)
      (item.up inSmall up02 (item.down inSmall inUpper up03 (r:=fun i => (x i).down) r (baseNat e)))
  decide

theorem basic_bitIn : works Harmonics.bitIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embed (x i).down)
      (item.up inSmall up02 (item.down inSmall inUpper up03 (r:=fun i => (x i).down) r (baseBool e)))
  decide

theorem basic_flagIn : works Harmonics.flagIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embed (x i).down)
      (item.up inSmall up02 (item.down inSmall inUpper up03 (r:=fun i => (x i).down) r (baseProp e)))
  decide

theorem basic_domainIn : works Harmonics.domainIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedOne (x i).down)
      (item.up inMiddle up12 (item.down inMiddle inUpper up13 (r:=fun i => (x i).down) r (baseSpace0 e)))
  decide

theorem basic_smallIn : works Harmonics.smallIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedOne (x i).down)
      (item.up inMiddle up12 (item.down inMiddle inUpper up13 (r:=fun i => (x i).down) r (basePoint0 e)))
  decide

theorem basic_familyIn : works Harmonics.familyIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo (x i).down)
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r (baseSpace1 e))
  decide

theorem basic_memberIn : works Harmonics.memberIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo (x i).down)
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r (basePoint1 e))
  decide

theorem basic_freeIn : works Harmonics.freeIn 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo (x i).down)
      (item.down inLarge inUpper up23 (r:=fun i => (x i).down) r h)
  decide

theorem basic_busOf : works Harmonics.busOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact label.list inLarge (A:=fun i => x i) r
  decide
end
end Rooks

/- RooksPanels -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem basic_mapOf : works Harmonics.mapOf 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact label.map inLarge (A:=fun i => (x i).1) (B:=fun i => (x i).2)
      (item.left r (baseSpace2 e) (baseSpace2 e)) (item.right r (baseSpace2 e) (baseSpace2 e))
  decide

theorem basic_behavior : works Harmonics.behavior 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact query.toFlag (readMap
      (item.left r (basePoint2 e) (label.prod inUpper (basePoint2 e) (basePoint2 e)))
      (item.left (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e))
      (item.right (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e)))
  decide

theorem basic_send : works Harmonics.send 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact query.toFlag (readList
      (item.left r (basePoint2 e) (label.prod inUpper (basePoint2 e) (basePoint2 e)))
      (item.left (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e))
      (item.right (item.right r (basePoint2 e) (label.prod inUpper (basePoint2 e)
        (basePoint2 e))) (basePoint2 e) (basePoint2 e)))
  decide

theorem basic_idle : works Harmonics.idle 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro I e Y x h r
  apply calcAt.later
  · exact topParcel (v:=fun i => Harmonics.embedTwo ([] : List (x i)))
      (label.empty inLarge (A:=fun i => x i) r)
  decide
end
end Rooks

/- RooksFixed -/
namespace Rooks
open Classical
noncomputable section

theorem starting {b} (r : b ∈ Harmonics.fixed) : works b 256 := by
  simp [Harmonics.fixed] at r
  rcases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact basic_onBit
  · exact basic_offBit
  · exact basic_onFlag
  · exact basic_nor
  · exact basic_start
  · exact basic_tick
  · exact basic_smallOf
  · exact basic_memberOf
  · exact basic_spaceOf
  · exact basic_clockIn
  · exact basic_bitIn
  · exact basic_flagIn
  · exact basic_domainIn
  · exact basic_smallIn
  · exact basic_familyIn
  · exact basic_memberIn
  · exact basic_freeIn
  · exact basic_busOf
  · exact basic_mapOf
  · exact basic_behavior
  · exact basic_send
  · exact basic_idle
end
end Rooks

/- RooksCommon -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {n : Nat} {a b : Jack}

theorem firstOK (u : price a ≤ n) (v : price b ≤ n) :
    works (Harmonics.first a b) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price b) + 12 ≤ _
    omega
  · change price a ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (item.left r (chart h a) (chart h b)) (by omega)

theorem secondOK (u : price a ≤ n) (v : price b ≤ n) :
    works (Harmonics.second a b) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price b) + 12 ≤ _
    omega
  · change price b ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (item.right r (chart h a) (chart h b)) (by omega)

theorem plugOK (u : price a ≤ n) (v : price b ≤ n) :
    works (Harmonics.plug a b) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (max (price a) (price b)+12) (price a) + 12 ≤ _
    omega
  · change price b ≤ _
    omega
  intro I e Y x h r
  have l := item.left r (label.map inUpper (chart h a) (chart h b)) (chart h a)
  have t := item.right r (label.map inUpper (chart h a) (chart h b)) (chart h a)
  exact calcAt.later (item.apply inUpper l t (chart h b)) (by omega)

theorem dirOK (u : price a ≤ n+12) : works (Harmonics.direct a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change price a ≤ _
    omega
  · change price a ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later r (Nat.zero_le _)

theorem eraseOK (u : price a ≤ n) : works (Harmonics.erase a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change price a ≤ _
    omega
  · change 12 ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (highUnitValue e) (by omega)

theorem equalOK (u : price a ≤ n) : works (Harmonics.equal a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price a) + 12 ≤ _
    omega
  · change 12 ≤ _
    omega
  intro I e Y x h r
  have l := item.left r (chart h a) (chart h a)
  have t := item.right r (chart h a) (chart h a)
  exact calcAt.later (item.test inUpper l t).toFlag (by omega)

theorem clearOK (u : price a ≤ n) : works (Harmonics.clear a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change 12 ≤ _
    omega
  · change price a + 12 ≤ _
    omega
  intro I e Y x h r
  exact calcAt.later (label.empty inUpper (chart h a)) (by omega)

theorem leadOK (u : price a ≤ n) : works (Harmonics.lead a) (n+128) := by
  refine ⟨?_,?_,?_⟩
  · change max (price a) (price a+12) + 12 ≤ _
    omega
  · change price a + 12 ≤ _
    omega
  intro I e Y x h r
  have l := item.left r (chart h a) (label.list inUpper (chart h a))
  have t := item.right r (chart h a) (label.list inUpper (chart h a))
  exact calcAt.later (item.cons inUpper l t) (by omega)
end
end Rooks

/- RooksCoupled -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {n : Nat} {a b c d : Jack}

theorem commonOK {S : List Jack} (h : ∀ i ∈ S, price i ≤ n)
    {f} (m : f ∈ Harmonics.common S) : works f (n+128) := by
  obtain ⟨a,u,v⟩ := List.mem_flatMap.mp m
  have z := h a u
  rcases List.mem_append.mp v with t|t
  · simp at t
    rcases t with rfl | rfl | rfl | rfl | rfl
    · exact dirOK (by omega)
    · exact eraseOK z
    · exact equalOK z
    · exact clearOK z
    · exact leadOK z
  rcases List.mem_append.mp t with p|p
  · cases a <;> simp [Harmonics.fitting] at p
    · change max _ _ + 12 ≤ n at z
      rcases p with rfl|rfl
      · exact firstOK (by omega) (by omega)
      · exact secondOK (by omega) (by omega)
    · change max _ _ + 12 ≤ n at z
      subst f
      exact plugOK (by omega) (by omega)
  obtain ⟨b,w,l⟩ := List.mem_flatMap.mp p
  have q := h b w
  simp at l
  rcases l with rfl|rfl|rfl|rfl
  · exact firstOK z q
  · exact secondOK z q
  · exact plugOK z q
  exact dirOK (by change max _ _ + 12 ≤ _; omega)

theorem serialOK {f : Link a b} {g : Link b c}
    (h : works ⟨a,b,f⟩ n) (l : works ⟨b,c,g⟩ n) :
    works ⟨a,c,fun Y x => g Y (f Y x)⟩ (n+128) := by
  refine ⟨Nat.le_trans h.src (Nat.le_add_right _ _),Nat.le_trans l.dst (Nat.le_add_right _ _),?_⟩
  intro I e Y x t v
  exact calcAt.later (l.go.atValue _ t (h.go e Y x t v)) (by omega)

theorem forkOK {f : Link a b} {g : Link a c}
    (h : works ⟨a,b,f⟩ n) (l : works ⟨a,c,g⟩ n) :
    works ⟨a,tensor b c,fun Y x => (f Y x,g Y x)⟩ (n+128) := by
  refine ⟨Nat.le_trans h.src (Nat.le_add_right _ _),?_,?_⟩
  · have u : price b ≤ n := h.dst
    have v : price c ≤ n := l.dst
    change max _ _ + 12 ≤ _
    omega
  intro I e Y x t v
  exact calcAt.later (item.pair inUpper (h.go e Y x t v) (l.go e Y x t v)) (by omega)

theorem socketOK {f : Link (tensor a b) c} (h : works ⟨tensor a b,c,f⟩ n) :
    works ⟨a,.map b c,fun Y x y => f Y (x,y)⟩ (n+128) := by
  have u : max (price a) (price b) + 12 ≤ n := h.src
  have v : price c ≤ n := h.dst
  refine ⟨show price a ≤ _ from by omega,show max (price b) (price c) + 12 ≤ _ from by omega,?_⟩
  intro I e Y x t l
  let B := fun i => port (Y i) b
  have p := item.pair inUpper (item.pull l (e.overOld B)) (e.point B)
  have d := calcAt.pull t (e.overOld B)
  have q := h.go.atValue (Y:=fun i : Sigma B => Y i.1) (fun i => (x i.1,i.2)) d p
  exact calcAt.later (item.lambda (g:=fun i y => f (Y i) (x i,y))
    (chart t b) (chart t c) q) (by omega)

theorem feedbackOK {f : Link (tensor a b) flag} (h : works ⟨tensor a b,flag,f⟩ n)
    (s : Harmonics.stable f) : works ⟨a,b,fun Y x => Classical.choose (s Y x)⟩ (n+128) := by
  have u : max (price a) (price b) + 12 ≤ n := h.src
  refine ⟨show price a ≤ _ from by omega,show price b ≤ _ from by omega,?_⟩
  intro I e Y x t l
  let B := fun i => port (Y i) b
  have p := item.pair inUpper (item.pull l (e.overOld B)) (e.point B)
  have d := calcAt.pull t (e.overOld B)
  have q := h.go.atValue (Y:=fun i : Sigma B => Y i.1) (fun i => (x i.1,i.2)) d p
  apply calcAt.later
  · apply item.byGraph (chart t b)
    apply (truth q).change
    intro i
    have g := choose_spec (s (Y i.1) (x i.1))
    exact ⟨fun z => (g.2 i.2 z).symm,fun z => by
      change (f (Y i.1) (x i.1,i.2)).down
      rw [z]
      exact g.1⟩
  omega
end
end Rooks

/- RooksWoven -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {n : Nat} {l : List Box} {f g b : Box}

theorem together (u : works f n) (v : works g n)
    (h : b ∈ Harmonics.serial f g ++ Harmonics.fork f g) : works b (n+128) := by
  rcases f with ⟨a,c,f⟩
  rcases g with ⟨j,k,g⟩
  rcases List.mem_append.mp h with h|h
  · unfold Harmonics.serial at h
    dsimp only at h
    split at h
    · next d =>
        subst j
        simp at h
        subst b
        exact serialOK u v
    simp at h
  unfold Harmonics.fork at h
  dsimp only at h
  split at h
  · next d =>
      subst j
      simp at h
      subst b
      exact forkOK u v
  simp at h

theorem opened (u : works f n) (h : b ∈ Harmonics.socket f) : works b (n+128) := by
  rcases f with ⟨a,c,f⟩
  cases a <;> simp [Harmonics.socket] at h
  subst b
  exact socketOK u

theorem looped (u : works f n) (h : b ∈ Harmonics.feedback f) : works b (n+128) := by
  rcases f with ⟨a,c,f⟩
  cases a <;> try exact absurd h (List.not_mem_nil)
  cases c <;> try exact absurd h (List.not_mem_nil)
  rw [Harmonics.feedback] at h
  split at h
  · next d =>
      simp at h
      subst b
      exact feedbackOK u d
  simp at h

theorem step (u : ∀ i ∈ l, works i n) (h : b ∈ Harmonics.wire l) : works b (n+128) := by
  unfold Harmonics.wire at h
  simp only [List.mem_append,List.mem_flatMap] at h
  rcases h with ((w|w)|(⟨f,v,t⟩|⟨f,v,t⟩))|⟨f,v,g,d,t⟩
  · exact (u b w).later (Nat.le_add_right _ _)
  · apply commonOK _ w
    intro a m
    obtain ⟨g,wg,r⟩ := List.mem_flatMap.mp m
    simp at r
    rcases r with rfl|rfl
    · exact (u g wg).src
    exact (u g wg).dst
  · exact opened (u f v) t
  · exact looped (u f v) t
  exact together (u f v) (u g d) (List.mem_append.mpr t)

theorem allBoxes (n) : ∀ b ∈ Harmonics.rack n, works b (256 + 128*n) := by
  induction n with
  | zero =>
    intro b u
    rw [Nat.mul_zero,Nat.add_zero]
    rcases List.mem_append.mp u with h|h
    · exact starting h
    apply commonOK (n:=128) _ h
    intro i h
    simp [Harmonics.bases] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact fun b m => step ih m
end
end Rooks

/- CadenceReturns -/
namespace Cadence
open Classical
noncomputable section

def abundant (s : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ s i

theorem thin {s} (h : abundant s) (f : Nat → Bool) :
    ∃ b, abundant (fun i => s i ∧ f i = b) := by
  by_cases u : abundant (fun i => s i ∧ f i = true)
  · exact ⟨_,u⟩
  have t : ∃ k, ¬ ∃ i, k ≤ i ∧ s i ∧ f i = true := Classical.not_forall.mp u
  obtain ⟨k,w⟩ := t
  refine ⟨false,fun n => ?_⟩
  obtain ⟨i,d,r⟩ := h (max k n)
  exact ⟨i,by omega,r,Bool.eq_false_iff.mpr (fun a => w ⟨i,by omega,r,a⟩)⟩

theorem windows (p : Nat → Bool) (k : Nat) :
    ∃ s, abundant s ∧ ∀ i j, s i → s j → ∀ r, r < k → p (i+r) = p (j+r) := by
  induction k with
  | zero =>
    refine ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩,?_⟩
    intros
    omega
  | succ k ih =>
    obtain ⟨s,h,d⟩ := ih
    obtain ⟨b,v⟩ := thin h (fun i => p (i+k))
    refine ⟨_,v,?_⟩
    rintro i j ⟨u,r⟩ ⟨w,q⟩ t a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|l
    · exact r.trans q.symm
    exact d i j u w t l

def agrees (p : Nat → Bool) (k : Nat) :=
  0 < k ∧ ∀ i, k ≤ i → p (i+k) = p i

def returns (p : Nat → Bool) (k : Nat) :=
  agrees p k ∧ ∀ u, agrees p u → k ≤ u

def common (k m : Nat) := 0 < m ∧ ∀ u, 0 < u → u ≤ k → ∃ j, m = u*j

def firstCommon (k m : Nat) := common k m ∧ ∀ v, common k v → m ≤ v

theorem again {p : Harmonics.Stream} {r a} (h : ∀ i, a ≤ i → p (i+r) = p i)
    (j i) (u : a ≤ i) : p (i+r*j) = p i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]

theorem back {p : Harmonics.Stream} (l : Harmonics.linear p) : ∃ k, agrees p k := by
  obtain ⟨k,t,w,b⟩ := l
  obtain ⟨s,u,v⟩ := windows p k
  obtain ⟨a,_,g⟩ := u 0
  obtain ⟨c,z,h⟩ := u (a+1)
  have d : ∀ j, ∀ r, r < k → p (a+j+r) = p (c+j+r) := by
    intro j
    induction j with
    | zero => exact v a c g h
    | succ j ih =>
      have eq : Harmonics.mix p (a+j) t = Harmonics.mix p (c+j) t := by
        clear v
        have all : ∀ t, Harmonics.inside k t →
            Harmonics.mix p (a+j) t = Harmonics.mix p (c+j) t := by
          intro t l
          induction t with
          | nil => rfl
          | cons x xs r =>
            rw [Harmonics.mix,Harmonics.mix,ih x (l x (by simp)),r (fun m p => l m (by simp [p]))]
        exact all _ w
      intro i m
      rw [show a+j.succ+i = a+j+(i+1) from by omega,show c+j.succ+i = c+j+(i+1) from by omega]
      rcases Nat.eq_or_lt_of_le m with rfl|r
      · rw [b,b,eq]
      exact ih _ r
  have kpos : ∀ i, a ≤ i → p (i+(c-a)) = p i := by
    intro i hi
    by_cases e : 0 < k
    · have m := d (i-a) 0 e
      rw [show a+(i-a)+0=i from by omega,show c+(i-a)+0=i+(c-a) from by omega] at m
      exact m.symm
    · have q : k = 0 := by omega
      subst k
      cases t with
      | nil => exact (b (i+(c-a))).trans (b i).symm
      | cons j js =>
        have := w j (by simp)
        omega
  refine ⟨(c-a)*(a+1),Nat.mul_pos (by omega) (by omega),?_⟩
  intro i u
  have := Nat.le_mul_of_pos_left (a+1) (show 0 < c-a from by omega)
  exact again kpos (a+1) i (by omega)

theorem someCommon (k) : ∃ m, common k m := by
  induction k with
  | zero => exact ⟨1,by decide,fun _ _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨m,r,d⟩ := ih
    refine ⟨m*(k+1),Nat.mul_pos r (by omega),?_⟩
    intro i p q
    rcases Nat.eq_or_lt_of_le q with rfl|z
    · exact ⟨m,Nat.mul_comm _ _⟩
    obtain ⟨a,t⟩ := d i p (by omega)
    exact ⟨a*(k+1),by rw [t,Nat.mul_assoc]⟩
end
end Cadence

/- CadenceOffsets -/
namespace Cadence
open Classical
noncomputable section
open Harmonics

def subject (p : Stream) := bank p ∧ linear p

theorem scale (l : List Stream) :
    ∃ p k, subject p ∧ returns p k ∧ ∀ q ∈ l, subject q → ∃ j, agrees q j ∧ j ≤ k := by
  induction l with
  | nil =>
    have u := pulseLinear Chime.delay
    obtain ⟨k,t⟩ := minimal (back u)
    exact ⟨_,_,⟨twoDelays.1,u⟩,t,by simp⟩
  | cons q l ih =>
    obtain ⟨p,k,w,r,a⟩ := ih
    by_cases d : subject q
    · obtain ⟨j,s⟩ := minimal (back d.2)
      rcases Nat.le_total j k with m|m
      · refine ⟨p,k,w,r,?_⟩
        intro g u v
        rcases List.mem_cons.mp u with rfl|b
        · exact ⟨_,s.1,m⟩
        exact a g b v
      refine ⟨q,j,d,s,?_⟩
      intro g u v
      rcases List.mem_cons.mp u with rfl|b
      · exact ⟨_,s.1,Nat.le_refl j⟩
      obtain ⟨t,f,e⟩ := a g b v
      exact ⟨_,f,Nat.le_trans e m⟩
    refine ⟨p,k,w,r,?_⟩
    intro g u v
    rcases List.mem_cons.mp u with rfl|b
    · exact absurd v d
    exact a g b v

theorem offsets :
    ∃ p k m, bank p ∧ returns p k ∧ firstCommon k m ∧ demand ≤ k+m := by
  obtain ⟨l,s⟩ := finiteBank
  obtain ⟨p,k,u,r,d⟩ := scale l
  obtain ⟨m,g⟩ := minimal (someCommon k)
  refine ⟨p,k,m,u.1,r,g,minimum.2 _ ⟨[k],?_,?_⟩⟩
  · exact fun j t => by
      have l := g.1.1
      simp at t
      omega
  intro q v w i
  obtain ⟨t,h,a⟩ := d q (s q v) ⟨v,w⟩
  obtain ⟨j,b⟩ := g.1.2 t h.1 a
  rw [← Nat.add_assoc,b,again h.2 j _ (by omega)]
  simp [mix]
end
end Cadence

/- CadenceHeight -/
namespace Cadence
open Classical
noncomputable section

def accelerate (T : (Nat → Nat) → Nat → Nat) (p : Nat → Nat) (x : Nat) :=
  Chime.advance T p (T p x) x

def shelves (T : (Nat → Nat) → Nat → Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0 => T
  | n+1 => accelerate (shelves T n)

def sweep (T : (Nat → Nat) → Nat → Nat) (p : Nat → Nat) (x : Nat) :=
  shelves T (p x) p x

def flight (p : Nat → Nat) := sweep (sweep Chime.second) p

def heightAt (p : Nat → Nat) (x : Nat) :=
  p (flight (Chime.height p) x + 2)

def testAt (Y : Type 2) (b : Nat → Bool) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ ∃ k m, returns b k ∧ firstCommon k m ∧
    heightAt p (k+m) ≤ i+j

def quota (k m : Nat) := heightAt Kinetic.pulse (k+m)

theorem costed {k m b} (h : returns b k) (u : firstCommon k m) (i j) :
    (∃ Y, testAt Y b i j) ↔ quota k m ≤ i+j := by
  constructor
  · rintro ⟨Y,p,s,k',m',b',c',v⟩
    have e : k' = k := Nat.le_antisymm (b'.2 _ h.1) (h.2 _ b'.1)
    subst k'
    have t : m' = m := Nat.le_antisymm (c'.2 _ u.1) (u.2 _ c'.1)
    subst m'
    rw [← (Harmonics.traceExactly p).mp ⟨Y,s⟩] at v
    exact v
  intro t
  obtain ⟨Y,l⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,l,k,m,h,u,t⟩
end
end Cadence

/- HarmonicsPrice -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.l_le {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=wires Clock (wires Clock Flag)) e (fun _ _ => Nat.le) 200 := by
  apply Gate.grow
  · let f := e.with Form.num
    let g := f.with Form.num
    let t := ((Gate.l_lt g).ap ((Form.num.here e).under Form.num)).ap (Form.num.here f).succ
    refine (Form.num.abstract (Form.num.map Form.truth) (Form.num.abstract Form.truth t)).congr ?_
    intro M i
    funext a b
    apply propext
    change Nat at a b
    change a < b + 1 ↔ a ≤ b
    omega
  decide

theorem Gate.cad_agrees {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock Flag))) e (fun _ _ => @Cadence.agrees) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h7 := Form.num.here h2
    let h9 := h3.with Form.num
    let h11 := h7.under Form.num
    let h13 := Form.num.here h3
    let h17 := ((h1.here e).under Form.num).under Form.num
    let h24 := (((Gate.l_le h9).ap h11).ap h13).imp ((h17.ap (((Gate.l_add h9).ap h13).ap h11)).test (h17.ap h13))
    let h27 := Form.num.abstract Form.truth ((((Gate.l_lt h3).ap (Gate.nat 0 h3)).ap h7).and (Form.num.every h24))
    exact (h1.abstract (Form.num.map Form.truth) h27)
  decide

theorem Gate.cad_returns {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock Flag))) e (fun _ _ => @Cadence.returns) 390 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h6 := (h1.here e).under Form.num
    let h8 := Form.num.here h2
    let h10 := h3.with Form.num
    let h14 := Form.num.here h3
    let h19 := ((Gate.l_le h10).ap (h8.under Form.num)).ap h14
    let h21 := Form.num.every ((((Gate.cad_agrees h10).ap (h6.under Form.num)).ap h14).imp h19)
    let h24 := Form.num.map Form.truth
    exact (h1.abstract h24 (Form.num.abstract Form.truth ((((Gate.cad_agrees h3).ap h6).ap h8).and h21)))
  decide

theorem Gate.cad_common {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun _ _ => @Cadence.common) 480 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h6 := Form.num.here h1
    let h8 := h2.with Form.num
    let h12 := Form.num.here h2
    let h27 := ((Gate.l_mul (h8.with Form.num)).ap (h12.under Form.num)).ap (Form.num.here h8)
    let h29 := Form.num.some (((h6.under Form.num).under Form.num).test h27)
    let h30 := (((Gate.l_le h8).ap h12).ap (((Form.num.here e).under Form.num).under Form.num)).imp h29
    let h32 := Form.num.every ((((Gate.l_lt h8).ap (Gate.nat 0 h8)).ap h12).imp h30)
    let h34 := Form.num.abstract Form.truth ((((Gate.l_lt h2).ap (Gate.nat 0 h2)).ap h6).and h32)
    exact (Form.num.abstract (Form.num.map Form.truth) h34)
  decide

theorem Gate.cad_firstCommon {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun _ _ => @Cadence.firstCommon) 570 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h5 := (Form.num.here e).under Form.num
    let h7 := Form.num.here h1
    let h9 := h2.with Form.num
    let h13 := Form.num.here h2
    let h18 := ((Gate.l_le h9).ap (h7.under Form.num)).ap h13
    let h20 := Form.num.every ((((Gate.cad_common h9).ap (h5.under Form.num)).ap h13).imp h18)
    let h23 := Form.num.map Form.truth
    exact (Form.num.abstract h23 (Form.num.abstract Form.truth ((((Gate.cad_common h2).ap h5).ap h7).and h20)))
  decide

theorem Gate.cad_accelerate {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Cadence.accelerate) 310 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := e.with h2
    let h4 := h3.with h1
    let h9 := ((h2.here e).under h1).under Form.num
    let h12 := (h1.here h3).under Form.num
    let h15 := Form.num.here h4
    let h18 := ((((Gate.q_advance (h4.with Form.num)).ap h9).ap h12).ap ((h9.ap h12).ap h15)).ap h15
    exact (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num h18)))
  decide

theorem Gate.cad_shelves {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires Clock (wires (wires Clock Clock) (wires Clock Clock))))) e (fun _ _ => @Cadence.shelves) 490 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h4 := h2.map (Form.num.map h2)
    let h5 := e.with h4
    let h6 := h5.with h2
    let h8 := (h4.here e).under h2
    let h9 := h2.here h5
    let h18 := (h8.under Form.num).ap (h9.under Form.num)
    let h19 := Form.num.here h6
    let h26 := Form.num.every ((h18.ap (h19.succ)).test ((Gate.cad_accelerate (h6.with Form.num)).ap (h18.ap h19)))
    refine h4.solve ((h2.every (((h8.ap h9).ap (Gate.nat 0 h6)).test h9)).and (h2.every h26)) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u k
      induction k with
      | zero => exact (a u).symm
      | succ k h => rw [Cadence.shelves.eq_2,b,← h]
    rintro rfl
    exact ⟨Cadence.shelves.eq_1,Cadence.shelves.eq_2⟩
  decide

theorem Gate.cad_sweep {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Cadence.sweep) 580 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := e.with h2
    let h4 := h3.with h1
    let h12 := (h1.here h3).under Form.num
    let h13 := Form.num.here h4
    let h15 := ((Gate.cad_shelves (h4.with Form.num)).ap (((h2.here e).under h1).under Form.num)).ap (h12.ap h13)
    exact (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num ((h15.ap h12).ap h13))))
  decide

theorem Gate.cad_flight {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Cadence.flight) 670 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := Gate.cad_sweep h2
    exact (h1.abstract h1 ((h3.ap (h3.ap (Gate.q_second h2))).ap (h1.here e)))
  decide

theorem Gate.cad_heightAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Cadence.heightAt) 760 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.cad_flight h3).ap ((Gate.q_height h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.cad_testAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock (fixedAt Bool)) (wires Clock (wires Clock Flag)))) e (fun Y _ => @Cadence.testAt Y) 3150 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.bit
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h4 := h3.with Form.num
    let h5 := Form.num.map Form.num
    let h6 := h4.with h5
    let h8 := h5.here h4
    let h10 := h6.with Form.num
    let h11 := h10.with Form.num
    let h18 := (((((h1.here e).under Form.num).under Form.num).under h5).under Form.num).under Form.num
    let h21 := (Form.num.here h6).under Form.num
    let h25 := Form.num.here h10
    let h32 := Gate.l_add h11
    let h35 := ((Gate.cad_heightAt h11).ap ((h8.under Form.num).under Form.num)).ap ((h32.ap h21).ap h25)
    let h46 := (((Form.num.here h3).under h5).under Form.num).under Form.num
    let h47 := (h32.ap (((((Form.num.here h2).under Form.num).under h5).under Form.num).under Form.num)).ap h46
    let h49 := (((Gate.cad_firstCommon h11).ap h21).ap h25).and (((Gate.l_le h11).ap h35).ap h47)
    let h52 := Form.num.some (Form.num.some ((((Gate.cad_returns h11).ap h18).ap h21).and h49))
    let h56 := Form.num.map Form.truth
    let h57 := Form.num.abstract h56 (Form.num.abstract Form.truth (h5.some (((Gate.l_traceOf h6).ap h8).and h52)))
    exact (h1.abstract (Form.num.map h56) h57)
  decide
end
end Harmonics

/- RooksStream -/
namespace Rooks
open Classical
noncomputable section
open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {I J K : Type 4} {e : Desk I} {f : Desk J} {p q : I → Prop}
    {x y z : I → Card} {n m k : Nat} {a : J → I}

abbrev ClockCard := ULift.{3} Nat

abbrev BitCard := ULift.{3} Bool

abbrev Signal := ClockCard → BitCard

def packed (p : Nat → Bool) : Signal := fun i => ULift.up (p i.down)

theorem bitCode {s : I → Bool} (d : query e (fun i => s i = true) n) :
    item e upper (fun i => ULift.up.{3} (s i)) (n+43) := by
  apply calcAt.later
  · apply item.byGraph (highBool e)
    apply ((item.test inUpper (e.point _) (highBit _)).iff (d.pull (e.overOld _))).change
    intro i
    cases i with
    | mk i v =>
      cases v with
      | up v => cases v <;> cases h : s i <;> simp
  omega

theorem signalAt {p : Nat → Bool} (d : Harmonics.bank p) {r : I → ClockCard}
    (v : item e upper r 0) :
    query e (fun i => p (r i).down = true) (256+128*Harmonics.limit+25) := by
  obtain ⟨g,m,rfl⟩ := d
  let a := fun _ : I => Type 2
  have z := allBoxes Harmonics.limit _ m
  have u := z.go (e.over a) (fun i => i.2) (fun i => r i.1)
    (e.point a) (item.pull v (e.overOld a))
  apply query.later
  · apply (query.some (P:=fun i Y => (g Y (r i)).down) (baseSpace2 e) (truth u)).change
    intro i
    simp [Harmonics.output]
  decide

theorem signal {p : Nat → Bool} (d : Harmonics.bank p) (e : Desk I) :
    item e upper (fun _ => packed p) (256+128*Harmonics.limit+128) := by
  apply calcAt.later
  · exact item.lambda (g:=fun _ => packed p) (highNat e) (highBool e)
      (bitCode (s:=fun i : (Σ _ : I, ClockCard) => p i.2.down) (signalAt d (e.point _)))
  decide

def priceBox : Box :=
  ⟨time,.map (.map time bit) (.map time (.map time flag)),fun Y _ b i j =>
    ULift.up (Cadence.testAt Y (fun n => (b (ULift.up n)).down) i.down j.down)⟩

theorem priceReady : priceBox ∈ Harmonics.rack 3150 :=
  Harmonics.Gate.cad_testAt Harmonics.desk Harmonics.Form.num

theorem queryPrice {p : Nat → Bool} (u : Harmonics.bank p) {Y : I → Type 2} (d : label e large Y 0)
    {i j : I → ClockCard} (a : item e upper i 12) (b : item e upper j 12) :
    query e (fun t => Cadence.testAt (Y t) p (i t).down (j t).down)
      (256+128*Harmonics.limit+192) := by
  have c := (allBoxes 3150 priceBox priceReady).go.atValue
    (fun _ => ULift.up 0) d (highZero e)
  have t := label.map inUpper (highNat e) (highProp e)
  have r := item.apply inUpper c (signal u e) (label.map inUpper (highNat e) t)
  have s := item.apply inUpper r a t
  have z := item.apply inUpper s b (highProp e)
  exact (truth z).later (by decide)
end
end Rooks

/- RooksBoard -/
namespace Rooks
open Classical
noncomputable section
set_option maxRecDepth 4096

abbrev Offer := ULift.{4} (Nat × Nat)

def opening : Desk Offer := ⟨2,fun w => start w.down.1 w.down.2⟩

theorem initialLeft : item opening upper (fun w => ULift.up.{3} w.down.1) 12 :=
  item.up inSmall up03 (names.read ⟨0,by decide,fun _ => rfl⟩)

theorem initialRight : item opening upper (fun w => ULift.up.{3} w.down.2) 12 :=
  item.up inSmall up03 (names.read ⟨1,by decide,fun _ => rfl⟩)

def cost := 256+128*Harmonics.limit+208

theorem charge {p k m} (u : Harmonics.bank p) (v : Cadence.returns p k)
    (s : Cadence.firstCommon k m) :
    ∃ g ∈ stock 2 cost, ∀ i j, win g (start i j) ↔ Cadence.quota k m ≤ i+j := by
  let a := fun _ : Offer => Type 2
  have l := opening.overOld a
  have q := queryPrice u (Y:=fun t : Sigma a => t.2) (opening.point a)
    (item.pull initialLeft l) (item.pull initialRight l)
  have t := query.some (P:=fun w Y => Cadence.testAt Y p w.down.1 w.down.2)
    (baseSpace2 opening) q
  obtain ⟨g,h,b⟩ := t.showNow
  exact ⟨g,h,fun i j => (b (ULift.up (i,j))).trans (Cadence.costed v s i j)⟩

theorem dimensions : checks.length = 63 ∧ rounds = 992436543 ∧ cost = 1363408 := by decide

theorem enough : cost ≤ rounds := by decide

theorem land {d g} (u : g ∈ stock 2 cost) (a : ∀ i j, win g (start i j) ↔ d ≤ i+j) :
    d+1 ≤ auction := by
  have grow : ∀ n, cost ≤ n → g ∈ stock 2 n := by
    intro n r
    induction r with
    | refl => exact u
    | step _ ih =>
      rw [stock]
      exact List.mem_append_left _ (List.mem_append_left _ ih)
  exact staircase (g:=fun i j => win g (start i j))
    (l:=challenges) (List.mem_map.mpr ⟨g,grow _ enough,rfl⟩) a

theorem size :
    ∃ k m, Harmonics.demand ≤ k+m ∧ Cadence.quota k m+1 ≤ auction := by
  obtain ⟨p,k,m,h,r,s,d⟩ := Cadence.offsets
  obtain ⟨g,b,c⟩ := charge h r s
  exact ⟨k,m,d,land b c⟩
end
end Rooks

/- CadenceRank -/
namespace Cadence
open Classical
noncomputable section
open TreeColors Chime
variable {T : Rate → Rate} {p q : Rate} {x y n m : Nat}

theorem faster (u : rising T) : rising (accelerate T) := by
  intro p s x h
  have := u.preserves s x h
  exact u.atLeast s h (show 1 ≤ T p x by omega)

theorem follows (u : rising T) (l : lifts T) : lifts (accelerate T) := by
  intro p q s t e x y h g
  exact (l.repeated u s t e (l p q s t e _ _ h g)) _ _ h g

theorem risingShelf (u : rising T) (i) : rising (shelves T i) := by
  induction i with
  | zero => exact u
  | succ _ ih => exact faster ih

theorem liftsShelf (u : rising T) (l : lifts T) (i) : lifts (shelves T i) := by
  induction i with
  | zero => exact l
  | succ j ih => exact follows (risingShelf u j) ih

theorem shelfOrder (u : rising T) (s : fast p) (h : 256 ≤ x) (w : n ≤ m) :
    shelves T n p x ≤ shelves T m p x := by
  induction w with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    have sz := (risingShelf u i).preserves s x h
    have r := (risingShelf u i).monotone s h (show 1 ≤ shelves T i p x by omega)
    exact Nat.le_trans ih r

theorem rises (u : rising T) : rising (sweep T) :=
  fun p s x h => risingShelf u (p x) p s x h

theorem obeys (u : rising T) (l : lifts T) : lifts (sweep T) := by
  intro p q s t e x y h g
  exact Nat.le_trans (liftsShelf u l (p x) p q s t e x y h g)
    (shelfOrder u t (Nat.le_trans h g) (e _ _ h g))

theorem overtakes (u : rising T) (s : fast p) (h : 256 ≤ x) :
    2 * advance T p x x < sweep T p x := by
  have sz := u.preserves s x h
  have v := s x h
  have g := u _ (u.repeated s x) x h
  have a := u.monotone s h (show x+1 ≤ T p x by omega)
  have b := shelfOrder u s h (show 1 ≤ p x by omega)
  exact Nat.lt_of_lt_of_le g (Nat.le_trans a b)

theorem takesOff : rising flight := rises (rises secondRises)

theorem carries : lifts flight := obeys (rises secondRises) (obeys secondRises secondLifts)
end
end Cadence

/- CadenceCost -/
namespace Cadence
open Classical
noncomputable section
open TreeColors Chime TreeColors.ArrowRows TreeColors.Summit
attribute [local irreducible] Summit.count rank92 rank93 rank94 ArrowRows.step repeatOp
  PlotScale.unit Kinetic.pulse Kinetic.heat Kinetic.capacitor

theorem oldAt {x y} (w : fits x y) :
    2^(step (Summit.count rank94) x) < height Kinetic.pulse y := by
  have hi := secondLifts _ _ (rowSpeed rank93) clockFast catches _ _ w.1 w.2
  have sz := secondRises.preserves (rowSpeed rank93) x w.1
  have a := Nat.le_trans hi (ticks _)
  have h := w.1
  have u := report (by omega) a (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) a)
  unfold step at u ⊢
  rw [Summit.count,rank94]
  unfold step
  exact u

theorem speed : fast (height Kinetic.pulse) := by
  intro x h
  have t := Nat.lt_trans Nat.lt_two_pow_self (oldAt (x:=x) ⟨h,Nat.le_refl _⟩)
  exact Nat.lt_trans (rowDoubles rank94 h) t

theorem tall : under (step (Summit.count rank94)) (height Kinetic.pulse) :=
  fun _ _ h g => Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self (oldAt ⟨h,g⟩))

theorem newAt {x y} (w : fits x y) :
    2^(step (Summit.count (flight (step (Summit.count rank94)))) x) <
      heightAt Kinetic.pulse y := by
  have hi := carries _ _ (rowSpeed rank94) speed tall _ _ w.1 w.2
  have sz := takesOff.preserves (rowSpeed rank94) x w.1
  have a := Nat.le_trans hi (ticks _)
  have h := w.1
  have u := report (by omega) a (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) a)
  unfold step at u ⊢
  rw [Summit.count]
  exact u
end
end Cadence

/- CadenceVictory -/
namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetyFifthMaximum :
    Rooks.placement (Rooks.board Rooks.challenges) ninetyFifthEntry ∧
    ∀ n, Rooks.placement (Rooks.board Rooks.challenges) n → n ≤ ninetyFifthEntry :=
  Rooks.best _

theorem ninetyFifthStaircase {d : Nat} {g : Rooks.Grid} {l : List Rooks.Grid}
    (u : g ∈ l) (h : ∀ i j, g i j ↔ d ≤ i+j) :
    d+1 ≤ Rooks.packing (Rooks.board l) := Rooks.staircase u h

theorem ninetyFifthRules :
    Rooks.checks.length = 63 ∧ Rooks.rounds = 992436543 ∧ Rooks.cost = 1363408 :=
  Rooks.dimensions

theorem ninetyFifthAllCircuits (n) :
    ∀ b ∈ Harmonics.rack n, Rooks.works b (256 + 128*n) := Rooks.allBoxes n

theorem ninetyFifthSignal :
    ∃ p k m, Harmonics.bank p ∧ Cadence.returns p k ∧ Cadence.firstCommon k m ∧
      ninetyFourthEntry ≤ k+m := Cadence.offsets

theorem ninetyFifthThreshold {p k m} (u : Harmonics.bank p) (v : Cadence.returns p k)
    (s : Cadence.firstCommon k m) :
    ∃ g ∈ Rooks.stock 2 Rooks.cost,
      ∀ i j, Rooks.win g (Rooks.start i j) ↔ Cadence.quota k m ≤ i+j := Rooks.charge u v s

theorem ninetyFifthSize :
    ∃ k m, ninetyFourthEntry ≤ k+m ∧ Cadence.quota k m+1 ≤ ninetyFifthEntry := Rooks.size
namespace Summit

def rank95 := Cadence.flight (step (count rank94))

theorem measured95 {x} (w : fits x ninetyFourthEntry) :
    2^(step (count rank95) x) < ninetyFifthEntry := by
  obtain ⟨k,m,u,v⟩ := ninetyFifthSize
  have a := Cadence.newAt ⟨w.1,Nat.le_trans w.2 u⟩
  exact Nat.lt_trans a v

theorem transfer95 {x} (w : fits x ninetyFourthEntry) :
    fits (step (count rank95) x) ninetyFifthEntry ∧
    step (count rank95) x < ninetyFifthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured95 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank95 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem ninetyFifthJump :
    repeatOp unit (Summit.count Summit.rank95 ninetyFourthEntry) ninetyFourthEntry < ninetyFifthEntry :=
  (Summit.transfer95 ⟨ninetyFourthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyFifthWins : ninetyFourthEntry < ninetyFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyFourthLarge))
    (Fresh.single ninetyFourthLarge PlotScale.ninetyFifthJump)

theorem ninetyFifthLarge : 256 ≤ ninetyFifthEntry :=
  Nat.le_trans ninetyFourthLarge (Nat.le_of_lt ninetyFifthWins)
end
end TreeColors
