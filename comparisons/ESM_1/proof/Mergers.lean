import Constraints


/- BinderyPlan -/
namespace Bindery
open Classical
noncomputable section

abbrev Catalogue := Nat → Prop

def bounded (f : Catalogue) := ∃ b, ∀ i, f i → i < b

def listed (book : List Catalogue) (i : Nat) :=
  ∃ f ∈ book, bounded f ∧ f i

inductive Plan where
  | single
  | fuse (l r : Plan)

def files : Plan → Nat
  | .single => 1
  | .fuse l r => files l + files r

def copies : Plan → Nat
  | .single => 0
  | .fuse l r => copies l + copies r + (files l + files r)

def feasible (book : List Catalogue) (n : Nat) :=
  ∃ a : List Nat, a.Nodup ∧ (∀ i, i ∈ a ↔ listed book i) ∧
    (a = [] ∧ n = 0 ∨ ∃ t, files t = a.length ∧ copies t = n)

def minimum (book : List Catalogue) :=
  if h : ∃ n, feasible book n ∧ ∀ m, feasible book m → n ≤ m then choose h else 0
end
end Bindery

/- BinderyField -/
namespace Bindery
open Classical
noncomputable section

abbrev Sample.{u} := (A : Type u) × A

abbrev unitOf.{u} {A : Type u} (a : A) : Sample.{u} := ⟨A,a⟩

inductive Spin where
  | root (colour : Nat) (label : Sample.{4}) (children : List Spin)

def join : Spin → Spin → Spin
  | .root i x c, t => .root i x (t::c)

inductive Site where
  | a | b | c
  deriving DecidableEq

def sites := [Site.a,.b,.c]

abbrev Setting := Site → Spin

abbrev Energy := Setting → Nat

def low {A : Type u} (cost : A → Nat) :=
  if t : ∃ n, (∃ x, cost x = n) ∧ ∀ y, n ≤ cost y then choose t else 0

def miss (x y : Spin) := if x = y then 0 else 1

def test {A : Type u} (f g : A → Spin) (i j : Site) : Energy :=
  fun s => low fun z => miss (s i) (f z) + miss (s j) (g z)

def sheet {A : Type u} (c : List (A → Spin)) : List Energy :=
  c.flatMap fun f => c.flatMap fun g =>
    sites.flatMap fun i => sites.map (test f g i)

def drift (i : Site) (s : Setting) (x : Spin) : Setting :=
  fun j => if j = i then x else s j

def relax (i : Site) (p : Energy) : Energy := fun s => low fun x => p (drift i s x)

def add (p q : Energy) : Energy := fun s => p s + q s

def cut (p q : Energy) : Energy := fun s => p s - q s

def extend (l : List Energy) : List Energy :=
  l ++ sites.flatMap (fun i => l.map (relax i)) ++
    l.flatMap fun p => l.flatMap fun q => [add p q,cut p q]

def nest (seed : List Energy) : Nat → List Energy
  | 0 => seed
  | d+1 => extend (nest seed d)
end
end Bindery

/- BinderySheets -/
namespace Bindery
open Classical
noncomputable section
universe u v

def spot0 (v : Sample.{0}) := Spin.root 0 (unitOf (ULift.up.{4} v)) []

def spot1 (v : Sample.{1}) := Spin.root 1 (unitOf (ULift.up.{4} v)) []

def spot2 (v : Sample.{2}) := Spin.root 2 (unitOf (ULift.up.{4} v)) []

def spot3 (v : Sample.{3}) := Spin.root 3 (unitOf (ULift.up.{4} v)) []

def top {A : Type 4} (v : A) := Spin.root 4 (unitOf v) []

def file (i : Nat) := spot0 (unitOf i)

/-- Measurements of labels and numeric displacements. -/
def scales :=
  sheet (A:=Spin) [id,fun _ => file 0,fun _ => spot0 (unitOf True),
    fun _ => spot0 (unitOf true),fun _ => spot0 (unitOf ()),
    fun _ => spot1 (unitOf Nat),fun _ => spot1 (unitOf Prop),
    fun _ => spot1 (unitOf Bool),fun _ => spot1 (unitOf Unit),
    fun _ => spot2 (unitOf Type),fun _ => spot2 (unitOf Sample.{0}),
    fun _ => spot3 (unitOf (Type 1)),fun _ => spot3 (unitOf Sample.{1}),
    fun _ => top (Type 2),fun _ => top Sample.{2}] ++
  sheet (A:=Spin × Spin) [Prod.fst,Prod.snd,fun z => join z.1 z.2] ++
  sheet (A:=Nat × Nat) [fun z => file z.1,fun z => file z.2,
    fun z => file (z.1+z.2),fun z => file (z.1+1),fun z => file (z.1*z.2)]

abbrev Row.{i} := (x : Sample.{i}) × (B : Type i) × (x.1 → B) × List x.1

def readings (a : Sample.{u} → Spin) (t : Type u → Spin) (b : Sample.{u} → Spin) :=
  sheet (A:=Row.{u}) [
    fun z => a z.1,
    fun z => b z.1,
    fun z => t z.1.1,
    fun z => a (unitOf (fun _ : z.1.1 => z.1.2)),
    fun z => join (a z.1) (a (unitOf z.2.2.2)),
    fun z => a (unitOf (z.1.2::z.2.2.2)),
    fun z => join (a (unitOf z.2.2.1)) (join (a z.1) (t z.2.1)),
    fun z => a (unitOf (z.2.2.1 z.1.2))] ++
  sheet (A:=Type u × Type u) [
    fun z => t z.1,
    fun z => t (List z.1),
    fun z => a (unitOf ([] : List z.1)),
    fun z => join (t z.1) (t z.2),
    fun z => t (z.1 × z.2),
    fun z => t (z.1 → z.2)] ++
  sheet (A:=Sample.{u} × Sample.{u}) [
    fun z => a z.1,fun z => a z.2,fun z => join (a z.1) (a z.2),
    fun z => a (unitOf (z.1.2,z.2.2))]
end
end Bindery

/- BinderyDeck -/
namespace Bindery
open Classical
noncomputable section

/-- Change the universe of an observation. -/
def view.{i,j} (a : Sample.{i} → Spin) (b : Type i → Spin)
    (c : Sample.{max i j} → Spin) (d : Type (max i j) → Spin) :=
  sheet (A:=Sample.{i}) [a, fun x => c (unitOf (ULift.up.{j} x.2))] ++
  sheet (A:=Type i) [b, fun A => d (ULift.{j} A)]

def tag0 (A : Type) := spot1 (unitOf A)

def tag1 (A : Type 1) := spot2 (unitOf A)

def tag2 (A : Type 2) := spot3 (unitOf A)

def tag3 (A : Type 3) := top A

def level0 := readings spot0 tag0 (fun x => spot1 (unitOf x)) ++
  view.{0,0} spot0 tag0 spot0 tag0 ++
  view.{0,1} spot0 tag0 spot1 tag1 ++
  view.{0,2} spot0 tag0 spot2 tag2 ++
  view.{0,3} spot0 tag0 spot3 tag3

def level1 := readings spot1 tag1 (fun x => spot2 (unitOf x)) ++
  view.{1,1} spot1 tag1 spot1 tag1 ++
  view.{1,2} spot1 tag1 spot2 tag2 ++
  view.{1,3} spot1 tag1 spot3 tag3

def level2 := readings spot2 tag2 (fun x => spot3 (unitOf x)) ++
  view.{2,2} spot2 tag2 spot2 tag2 ++ view.{2,3} spot2 tag2 spot3 tag3

def level3 := readings spot3 tag3 top ++ view.{3,3} spot3 tag3 spot3 tag3

def one : Energy := fun _ => 1

def seed := one :: (scales ++ level0 ++ level1 ++ level2 ++ level3)

def depth := 2 ^ seed.length

def catalogues := (nest seed depth).map fun p n => p (fun _ => file n) = 0

def total := minimum catalogues
end
end Bindery

/- ColorBindery -/
namespace TreeColors

noncomputable def ninetyEighthEntry := Bindery.total
end TreeColors

/- BinderySharp -/
namespace Bindery
open Classical
noncomputable section

/-- Every depth d supplies a lower bound, even for an unbalanced tree. -/
theorem line (t : Plan) (d : Nat) : (d+1)*files t ≤ copies t + 2^d := by
  induction t generalizing d with
  | single =>
    simp only [files,copies,Nat.mul_one,Nat.zero_add]
    exact Nat.lt_two_pow_self
  | fuse l r a b =>
    rw [files,copies]
    cases d with
    | zero => simp; omega
    | succ d =>
      have x := a d
      have y := b d
      rw [Nat.succ_mul,Nat.mul_add,Nat.pow_succ]
      omega

/-- Every point between adjacent powers of two lies on the line. -/
theorem onLine (d : Nat) {n : Nat} (a : 2^d ≤ n) (b : n ≤ 2^(d+1)) :
    ∃ t, files t = n ∧ copies t + 2^(d+1) = (d+2)*n := by
  induction d generalizing n with
  | zero =>
    change 1 ≤ n at a
    change n ≤ 2 at b
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact ⟨.single,rfl,rfl⟩
    exact ⟨.fuse .single .single,rfl,rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at b
    rw [Nat.pow_succ] at a b
    let k := min (2^(d+1)) (n-2^d)
    have u : k = min (2^d * 2) (n-2^d) := by rw [← Nat.pow_succ]
    obtain ⟨l,h,p⟩ := ih (n:=k) (by omega) (by rw [Nat.pow_succ]; omega)
    obtain ⟨r,g,q⟩ := ih (n:=n-k) (by omega) (by rw [Nat.pow_succ]; omega)
    have m : k+(n-k) = n := by omega
    refine ⟨.fuse l r,by rw [files,h,g,m],?_⟩
    rw [copies,h,g,m,Nat.pow_succ,Nat.succ_mul]
    have e := Nat.mul_add (d+2) k (n-k)
    rw [m] at e
    omega
end
end Bindery

/- BinderyCost -/
namespace Bindery
open Classical
noncomputable section

theorem band {n : Nat} (p : 0 < n) : ∃ d, 2^d ≤ n ∧ n ≤ 2^(d+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : n = 0
    · exact ⟨0,by omega,by rw [a]; decide⟩
    obtain ⟨d,b,c⟩ := ih (by omega)
    by_cases q : n + 1 ≤ 2^(d+1)
    · exact ⟨d,by omega,q⟩
    exact ⟨d+1,by omega,by rw [Nat.pow_succ]; omega⟩

theorem cutoff (book : List Catalogue) : bounded (listed book) := by
  induction book with
  | nil => exact ⟨0,by simp [listed]⟩
  | cons f b ih =>
    obtain ⟨k,h⟩ := ih
    by_cases a : bounded f
    · obtain ⟨m,t⟩ := a
      refine ⟨max m k,?_⟩
      rintro i ⟨g,v,w,u⟩
      rcases List.mem_cons.mp v with rfl|z
      · exact Nat.lt_of_lt_of_le (t i u) (Nat.le_max_left _ _)
      exact Nat.lt_of_lt_of_le (h i ⟨_,z,w,u⟩) (Nat.le_max_right _ _)
    refine ⟨k,?_⟩
    rintro i ⟨g,v,w,u⟩
    exact h i ⟨_,(List.mem_cons.mp v).resolve_left (by rintro rfl; exact a w),w,u⟩

def names (b : List Catalogue) (a : List Nat) :=
  a.Nodup ∧ ∀ i, i ∈ a ↔ listed b i
variable {b : List Catalogue} {a l : List Nat} {n m d : Nat}

theorem index (b) : ∃ a, names b a := by
  obtain ⟨k,u⟩ := cutoff b
  refine ⟨(List.range k).filter (fun i => decide (listed b i)),
    List.nodup_range.sublist List.filter_sublist,?_⟩
  intro i
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨u i h,h⟩⟩

theorem names.same (x : names b a) (y : names b l) : a.length = l.length :=
  Nat.le_antisymm (x.1.length_le_of_subset (fun i h => (y.2 i).mpr ((x.2 i).mp h)))
    (y.1.length_le_of_subset (fun i h => (x.2 i).mpr ((y.2 i).mp h)))

theorem floorCost (u : names b a) (w : feasible b n) (d) :
    (d+1)*a.length ≤ n + 2^d := by
  obtain ⟨l,h,e,v⟩ := w
  rw [u.same ⟨h,e⟩]
  rcases v with ⟨rfl,_⟩|⟨t,r,s⟩
  · simp
  rw [← r,← s]
  exact line _ _

theorem optimum (b) : feasible b (minimum b) ∧ ∀ m, feasible b m → minimum b ≤ m := by
  have ok : ∃ n, feasible b n ∧ ∀ m, feasible b m → n ≤ m := by
    obtain ⟨a,u⟩ := index b
    by_cases e : a = []
    · exact ⟨0,⟨a,u.1,u.2,.inl ⟨e,rfl⟩⟩,fun _ _ => Nat.zero_le _⟩
    obtain ⟨d,p,q⟩ := band (List.length_pos_iff.mpr e)
    obtain ⟨t,j,k⟩ := onLine d p q
    exact ⟨_,⟨a,u.1,u.2,.inr ⟨t,j,rfl⟩⟩,fun m w => by
      have : (d+2)*a.length ≤ m + 2^(d+1) := floorCost u w (d+1)
      omega⟩
  rw [minimum,dite_eq_left ok]
  exact choose_spec ok

theorem sharp (u : names b a) (p : 2^d ≤ a.length) (q : a.length ≤ 2^(d+1)) :
    minimum b + 2^(d+1) = (d+2)*a.length := by
  obtain ⟨t,h,e⟩ := onLine d p q
  have a₁ := (optimum b).2 (copies t) ⟨_,u.1,u.2,.inr ⟨_,h,rfl⟩⟩
  have a₂ : (d+2)*a.length ≤ minimum b + 2^(d+1) := floorCost u (optimum b).1 (d+1)
  omega
end
end Bindery

/- BinderyLow -/
namespace Bindery
open Classical
noncomputable section
universe u
variable {A : Type u} {p q : Energy} {i j : Site} {s : Setting} {f g : A → Spin}

theorem attains (cost : A → Nat) (x : A) :
    (∃ y, cost y = low cost) ∧ ∀ y, low cost ≤ cost y := by
  have best : ∃ n, (∃ y, cost y = n) ∧ ∀ y, n ≤ cost y := by
    suffices h : ∀ k, (∃ y, cost y = k) → ∃ n, (∃ y, cost y = n) ∧ ∀ y, n ≤ cost y from
      h _ ⟨x,rfl⟩
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a
      by_cases h : ∃ y, cost y < k
      · obtain ⟨y,t⟩ := h
        exact ih _ t ⟨y,rfl⟩
      exact ⟨k,a,fun y => Nat.le_of_not_lt fun e => h ⟨y,e⟩⟩
  rw [low,dite_eq_left best]
  exact choose_spec best

theorem lowZero (cost : A → Nat) (x : A) : low cost = 0 ↔ ∃ y, cost y = 0 := by
  obtain ⟨⟨y,a⟩,h⟩ := attains cost x
  constructor
  · exact fun e => ⟨y,a.trans e⟩
  rintro ⟨z,e⟩
  exact Nat.eq_zero_of_le_zero (e ▸ h z)

theorem exactTest (z : A) :
    test f g i j s = 0 ↔ ∃ x, s i = f x ∧ s j = g x := by
  unfold test
  rw [lowZero _ z]
  simp [miss]

theorem exactRelax :
    relax i p s = 0 ↔ ∃ x, p (drift i s x) = 0 :=
  lowZero _ (s i)

@[simp] theorem driftSame {x} : drift i s x i = x := by simp [drift]

theorem driftOther {x} (h : j ≠ i) : drift i s x j = s j := by simp [drift,h]
end
end Bindery

/- BinderyForm -/
namespace Bindery
open Classical
noncomputable section
universe u
variable {n m : Nat} {p q : Energy} {i j : Site} {P Q : Setting → Prop}

def drawn (P : Setting → Prop) (n : Nat) :=
  ∃ p ∈ nest seed n, ∀ s, p s = 0 ↔ P s

theorem stage (h : p ∈ nest seed n) (u : n ≤ m) : p ∈ nest seed m := by
  induction u with
  | refl => exact h
  | step _ ih =>
    rw [nest,extend]
    exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem drawn.raise (h : drawn P n) (u : n ≤ m) : drawn P m := by
  obtain ⟨p,v,w⟩ := h
  exact ⟨_,stage v u,w⟩

theorem drawn.congr (h : drawn P n) (e : ∀ s, P s ↔ Q s) : drawn Q n := by
  obtain ⟨p,v,w⟩ := h
  exact ⟨_,v,fun s => (w s).trans (e s)⟩

theorem drawn.and (h : drawn P n) (k : drawn Q n) :
    drawn (fun s => P s ∧ Q s) (n+1) := by
  obtain ⟨p,v,w⟩ := h
  obtain ⟨q,t,u⟩ := k
  refine ⟨add p q,?_,fun s => by simp [add,w,u]⟩
  rw [nest,extend]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,v,List.mem_flatMap.mpr ⟨_,t,List.mem_cons_self⟩⟩)

theorem drawn.neg (h : drawn P n) : drawn (fun s => ¬ P s) (n+1) := by
  obtain ⟨p,v,w⟩ := h
  refine ⟨cut one p,?_,fun s => ?_⟩
  · rw [nest,extend]
    have a := stage (p:=one) (n:=0) (by exact List.mem_cons_self) (Nat.zero_le n)
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,a,List.mem_flatMap.mpr ⟨_,v,by simp⟩⟩)
  change 1 - p s = 0 ↔ ¬ P s
  rw [← w]
  omega

theorem site (i) : i ∈ sites := by cases i <;> simp [sites]

theorem drawn.choose (h : drawn P n) (i : Site) :
    drawn (fun s => ∃ x, P (drift i s x)) (n+1) := by
  obtain ⟨p,v,w⟩ := h
  refine ⟨relax i p,?_,fun s => by simp only [exactRelax,w]⟩
  rw [nest,extend]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,site i,List.mem_map.mpr ⟨_,v,rfl⟩⟩))

theorem read {A : Type u} {l : List (A → Spin)} (r : sheet l ⊆ seed)
    {f g} (v : f ∈ l) (w : g ∈ l) (z : A) (i j) :
    drawn (fun s => ∃ y, s i = f y ∧ s j = g y) 0 := by
  refine ⟨test f g i j,r ?_,fun s => exactTest z⟩
  exact List.mem_flatMap.mpr ⟨_,v,List.mem_flatMap.mpr ⟨_,w,
    List.mem_flatMap.mpr ⟨_,site i,List.mem_map.mpr ⟨_,site j,rfl⟩⟩⟩⟩
end
end Bindery

/- BinderyEncode -/
namespace Bindery
open Classical
noncomputable section
open Locks

def plant : Object → Spin
  | .literal i v => .root i v []
  | .pair x y => join (plant x) (plant y)

theorem leaf {x y i v} : join x y ≠ .root i v [] := by
  cases x
  simp [join]

theorem split {w x y z} (e : join w x = join y z) : w = y ∧ x = z := by
  cases w
  cases y
  simp only [join,Spin.root.injEq,List.cons.injEq] at e
  exact ⟨by simp only [Spin.root.injEq]; exact ⟨e.1,e.2.1,e.2.2.2⟩,e.2.2.1⟩

theorem injective {x y} (e : plant x = plant y) : x = y := by
  induction x generalizing y with
  | literal i v =>
    cases y with
    | literal j w => simp [plant] at e; rw [e.1,e.2]
    | pair _ _ => exact absurd e.symm leaf
  | pair _ _ a b =>
    cases y with
    | literal _ _ => exact absurd e leaf
    | pair _ _ =>
      rw [plant,plant] at e
      rw [a (split e).1,b (split e).2]

theorem covers (z : Spin) : ∃ o, plant o = z := by
  cases z with
  | root i v l =>
    cases l with
    | nil => exact ⟨.literal i v,rfl⟩
    | cons h t =>
      obtain ⟨x,r⟩ := covers (.root i v t)
      obtain ⟨y,s⟩ := covers h
      exact ⟨.pair x y,by rw [plant,r,s];rfl⟩
termination_by sizeOf z
decreasing_by all_goals simp_wf; omega

def unplant (z : Spin) := choose (covers z)

@[simp] theorem right (z : Spin) : plant (unplant z) = z := choose_spec (covers z)

@[simp] theorem back (x : Object) : unplant (plant x) = x := injective (right _)
end
end Bindery

/- BinderySee -/
namespace Bindery
open Classical
noncomputable section
open Locks

def visible (r : Rel) (n : Nat) :=
  ∀ i j, drawn (fun s => r (unplant (s i)) (unplant (s j))) n
variable {r q : Rel} {n m : Nat}

theorem visible.raise (h : visible r n) (u : n ≤ m) : visible r m :=
  fun i j => (h i j).raise u

theorem visible.converse (h : visible r n) : visible (backwards r) n :=
  fun i j => h j i

theorem visible.complement (h : visible r n) : visible (outside r) (n+1) :=
  fun i j => (h i j).neg

theorem visible.intersection (h : visible r n) (t : visible q n) :
    visible (meet r q) (n+1) := fun i j => (h i j).and (t i j)

theorem spare (i j : Site) : ∃ k, i ≠ k ∧ j ≠ k := by
  cases i <;> cases j <;> first
    | exact ⟨.a,by decide⟩
    | exact ⟨.b,by decide⟩
    | exact ⟨.c,by decide⟩

theorem visible.path (h : visible r n) (t : visible q n) :
    visible (through r q) (n+2) := by
  intro i j
  obtain ⟨k,u,v⟩ := spare i j
  apply (((h i k).and (t k j)).choose k).congr
  intro s
  simp only [driftOther u,driftOther v,driftSame,through]
  constructor
  · rintro ⟨x,b⟩
    exact ⟨_,b⟩
  rintro ⟨x,b⟩
  exact ⟨plant x,by rw [back];exact b⟩

theorem raw {A : Type u} {l : List (A → Spin)} (h : sheet l ⊆ seed)
    {f g} (a : f ∈ l) (b : g ∈ l) (z : A)
    (e : ∀ x y, r x y ↔ ∃ w, plant x = f w ∧ plant y = g w) :
    visible r 0 := by
  intro i j
  apply (read h a b z i j).congr
  intro s
  rw [e,right,right]
end
end Bindery

/- BinderyShelf -/
namespace Bindery
open Classical
noncomputable section
open Locks
universe u v

def stock (l : List Energy) := l ⊆ seed
variable {l r : List Energy}

theorem stock.left (h : stock (l ++ r)) : stock l :=
  fun _ u => h (List.mem_append_left _ u)

theorem stock.right (h : stock (l ++ r)) : stock r :=
  fun _ u => h (List.mem_append_right _ u)

theorem mainStock : stock (scales ++ level0 ++ level1 ++ level2 ++ level3) :=
  fun _ h => List.mem_cons_of_mem _ h

theorem shelf : stock scales := mainStock.left.left.left.left

theorem shelf0 : stock level0 := mainStock.left.left.left.right

theorem shelf1 : stock level1 := mainStock.left.left.right

theorem shelf2 : stock level2 := mainStock.left.right

theorem shelf3 : stock level3 := mainStock.right

theorem planted {x y} : plant x = plant y ↔ x = y :=
  ⟨injective,congrArg _⟩

theorem frames {A : Type u} {l : List (A → Spin)} (h : stock (sheet l))
    (x y : A → Object) (a : (fun i => plant (x i)) ∈ l)
    (b : (fun i => plant (y i)) ∈ l) (z : A) :
    visible (arc x y) 0 :=
  raw h a b z fun i j => by simp only [arc,planted]

theorem frames₂ {A : Type u} {B : Type v} {l : List (A × B → Spin)} (h : stock (sheet l))
    (x : A → Object) (y : B → Object) (f : A → B → Object)
    (a : (fun z => join (plant (x z.1)) (plant (y z.2))) ∈ l)
    (b : (fun z => plant (f z.1 z.2)) ∈ l) (z : A × B) :
    visible (both x y f) 0 := by
  apply raw h a b z
  intro i j
  constructor
  · rintro ⟨m,n,rfl,rfl⟩
    exact ⟨(m,n),rfl,rfl⟩
  rintro ⟨⟨m,n⟩,p,q⟩
  exact ⟨m,n,injective p,injective q⟩

def seen (s : List Rel) := ∀ r ∈ s, visible r 0
variable {x y : List Rel} {a : Rel}

theorem seen.cons (p : visible a 0) (q : seen x) : seen (a::x) := by
  intro r h
  rcases List.mem_cons.mp h with rfl|h
  · exact p
  exact q _ h

theorem seen.push (p : seen x) (q : seen y) : seen (x++y) :=
  fun _ h => (List.mem_append.mp h).elim (p _) (q _)

theorem seen.nil : seen [] := by simp [seen]

theorem firstColumn {α : Type u} {a : α} {l : List α} : a ∈ a::l :=
  List.mem_cons_self

theorem nextColumn {α : Type u} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b::l :=
  List.mem_cons_of_mem _ h
end
end Bindery

/- BinderyFrame -/
namespace Bindery
open Classical
noncomputable section
open Locks
universe u

def point.{i} : Sample.{i} := unitOf (ULift.up.{i} ())
variable {data : Val.{u} → Object} {kind : Type u → Object} {box : Val.{u} → Object}

def shelves (data : Val.{u} → Object) (kind : Type u → Object) (box : Val.{u} → Object) :=
  stock (readings (plant ∘ data) (plant ∘ kind) (plant ∘ box))

theorem general {A : Type u} {B : Type v} (x : A → Object) (y : A → Object)
    {l : List (B → Spin)} (h : stock (sheet l)) (e : B → A)
    (p : (fun i => plant (x (e i))) ∈ l) (q : (fun i => plant (y (e i))) ∈ l)
    (r : ∀ a, ∃ b, e b = a) (b : B) : visible (arc x y) 0 := by
  apply raw h p q b
  intro i j
  constructor
  · rintro ⟨a,rfl,rfl⟩
    obtain ⟨k,g⟩ := r a
    exact ⟨k,by rw [g],by rw [g]⟩
  rintro ⟨k,s,t⟩
  exact ⟨e k,injective s,injective t⟩

def unitRow (a : Sample.{u}) : Row.{u} := ⟨a,_,id,[]⟩

theorem rowProjection (x : Sample.{u}) : ∃ r : Row.{u}, r.1 = x := ⟨unitRow x,rfl⟩

theorem boxed (h : shelves data kind box) : visible (arc data box) 0 :=
  general data box (stock.left (stock.left h)) Sigma.fst
    firstColumn (nextColumn firstColumn) rowProjection (unitRow point)

theorem allReadings (h : shelves data kind box) : seen (rules data kind) := by
  unfold shelves readings at h
  have a := h.left.left
  have b := h.left.right
  have w := h.right
  have every (A : Type u) : ∃ z : Type u × Type u, z.1 = A := ⟨(A,A),rfl⟩
  let e : Type u × Type u := (point.1,point.1)
  unfold rules
  refine .cons (general _ _ a Sigma.fst firstColumn (nextColumn (nextColumn (firstColumn)))
    rowProjection (unitRow point)) ?_
  refine .cons (general _ _ a Sigma.fst firstColumn (nextColumn (nextColumn (nextColumn (firstColumn))))
    rowProjection (unitRow point)) ?_
  refine .cons (general _ _ b Prod.fst firstColumn (nextColumn (firstColumn)) every e) ?_
  refine .cons (general _ _ b Prod.fst firstColumn (nextColumn (nextColumn (firstColumn))) every e) ?_
  refine .cons (frames₂ b _ _ _ (nextColumn (nextColumn (nextColumn (firstColumn))))
    (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn))))) e) ?_
  refine .cons (frames₂ b _ _ _ (nextColumn (nextColumn (nextColumn (firstColumn))))
    (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))) e) ?_
  refine .cons (frames₂ w _ _ _ (nextColumn (nextColumn (firstColumn)))
    (nextColumn (nextColumn (nextColumn (firstColumn)))) (point,point)) ?_
  refine .cons (raw a (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))
    (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))) (unitRow point) ?_) ?_
  · intro x y
    constructor
    · rintro ⟨v,l,rfl,rfl⟩
      exact ⟨⟨v,_,id,l⟩,rfl,rfl⟩
    rintro ⟨⟨v,_,_,l⟩,p,q⟩
    exact ⟨v,l,injective p,injective q⟩
  refine .cons (raw a (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))))
    (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (nextColumn (firstColumn)))))))) (unitRow point) ?_) .nil
  intro x y
  constructor
  · rintro ⟨v,A,f,rfl,rfl⟩
    exact ⟨⟨v,A,f,[]⟩,rfl,rfl⟩
  rintro ⟨⟨v,A,f,_⟩,p,q⟩
  exact ⟨v,A,f,injective p,injective q⟩
end
end Bindery

/- BinderyNative -/
namespace Bindery
open Classical
noncomputable section
open Locks

theorem tags.{i,j} (a : Val.{i} → Object) (b : Type i → Object)
    (c : Val.{max i j} → Object) (d : Type (max i j) → Object)
    (h : stock (view.{i,j} (plant ∘ a) (plant ∘ b) (plant ∘ c) (plant ∘ d))) :
    seen (shift.{i,j} a b c d) :=
  .cons (frames h.left _ _ firstColumn (nextColumn firstColumn) point)
    (.cons (frames h.right _ _ firstColumn (nextColumn firstColumn) point.1) .nil)

theorem data0 : shelves ground (fun A => first (put A)) (fun v => first (put v)) :=
  shelf0.left.left.left.left

theorem data1 : shelves first (fun A => second (put A)) (fun v => second (put v)) :=
  shelf1.left.left.left

theorem data2 : shelves second (fun A => third (put A)) (fun v => third (put v)) :=
  shelf2.left.left

theorem data3 : shelves third fourth (fun v => .literal 4 (put v)) :=
  shelf3.left

theorem typing (h : seen base) : seen operations := by
  unfold operations
  refine .push ?_ (tags.{2,3} second (fun A => third (put A)) third fourth shelf2.right)
  refine .push ?_ (tags.{1,3} first (fun A => second (put A)) third fourth shelf1.right)
  refine .push ?_ (tags.{1,2} first (fun A => second (put A)) second (fun A => third (put A)) shelf1.left.right)
  refine .push ?_ (tags.{0,3} ground (fun A => first (put A)) third fourth shelf0.right)
  refine .push ?_ (tags.{0,2} ground (fun A => first (put A)) second (fun A => third (put A)) shelf0.left.right)
  refine .push ?_ (tags.{0,1} ground (fun A => first (put A)) first (fun A => second (put A)) shelf0.left.left.right)
  refine .push ?_ (tags.{3,3} third fourth third fourth shelf3.right)
  refine .push ?_ (tags.{2,2} second (fun A => third (put A)) second (fun A => third (put A)) shelf2.left.right)
  refine .push ?_ (tags.{1,1} first (fun A => second (put A)) first (fun A => second (put A)) shelf1.left.left.right)
  refine .push ?_ (tags.{0,0} ground (fun A => first (put A)) ground (fun A => first (put A)) shelf0.left.left.left.right)
  exact ((((h.push (allReadings data0)).push (allReadings data1)).push
    (allReadings data2)).push (allReadings data3))
end
end Bindery

/- BinderyBase -/
namespace Bindery
open Classical
noncomputable section
open Locks

theorem identity : visible Eq 0 := by
  apply raw shelf.left.left firstColumn firstColumn (file 0)
  intro x y
  constructor
  · rintro rfl
    exact ⟨_,rfl,rfl⟩
  rintro ⟨_,p,q⟩
  exact injective (p.trans q.symm)

theorem branchA : visible Locks.left 0 := by
  apply raw shelf.left.right (nextColumn (nextColumn firstColumn)) firstColumn (file 0,file 0)
  intro x y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(plant y,plant z),rfl,rfl⟩
  rintro ⟨⟨w,t⟩,p,q⟩
  refine ⟨unplant t,injective ?_⟩
  rw [plant,right,q]
  exact p

theorem branchB : visible Locks.right 0 := by
  apply raw shelf.left.right (nextColumn (nextColumn firstColumn))
    (nextColumn firstColumn) (file 0,file 0)
  intro x y
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(plant z,plant y),rfl,rfl⟩
  rintro ⟨⟨w,t⟩,p,q⟩
  refine ⟨unplant w,injective ?_⟩
  rw [plant,right,q]
  exact p

theorem offsets : visible weak 0 := by
  apply raw shelf.right firstColumn (nextColumn (nextColumn firstColumn)) (0,0)
  intro x y
  constructor
  · rintro ⟨i,j,rfl,rfl,e⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    exact ⟨(i,k),rfl,rfl⟩
  rintro ⟨⟨i,j⟩,p,q⟩
  exact ⟨i,i+j,injective p,injective q,Nat.le_add_right _ _⟩

theorem plusOne : visible successor 0 := by
  unfold successor
  exact general _ _ shelf.right Prod.fst firstColumn
    (nextColumn (nextColumn (nextColumn firstColumn))) (fun i => ⟨(i,0),rfl⟩) (0,0)

theorem constant {l : List (Spin → Spin)} (a : stock (sheet l)) (u : id ∈ l)
    {d : Object} (v : (fun _ : Spin => plant d) ∈ l) : visible (fixed d) 0 := by
  apply raw a u v (file 0)
  intro x y
  constructor
  · intro h
    exact ⟨plant x,rfl,congrArg _ h⟩
  rintro ⟨_,_,p⟩
  exact injective p
end
end Bindery

/- BinderySeed -/
namespace Bindery
open Classical
noncomputable section
open Locks

theorem primaries : seen operations := by
  apply typing
  unfold base
  refine .push (.push (.cons identity (.cons branchA
    (.cons branchB (.cons plusOne (.cons offsets .nil))))) ?_)
    (.cons (boxed data0) (.cons (boxed data1) (.cons (boxed data2) (.cons (boxed data3) .nil))))
  simp only [List.map_cons,List.map_nil]
  repeat' first
    | exact seen.nil
    | refine .cons (constant shelf.left.left firstColumn ?_) ?_
    | exact firstColumn
    | apply nextColumn

theorem flatSize {A : Type u} {B : Type v} {n : Nat} (l : List A) (f : A → List B)
    (u : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,List.length_cons,
      u,ih,Nat.succ_mul,Nat.add_comm]

theorem sizeOfTable {A : Type u} (c : List (A → Spin)) :
    (sheet c).length = c.length * (c.length * 9) := by
  unfold sheet
  apply flatSize
  intro f
  apply flatSize
  intro g
  rfl

theorem seedSize : seed.length = 7228 := by
  simp only [seed,scales,level0,level1,level2,level3,readings,view,List.length_cons,
    List.length_append,sizeOfTable,List.length_nil]
end
end Bindery

/- BinderyBuild -/
namespace Bindery
open Classical
noncomputable section
open Locks

theorem simulate {n} {r : Rel} (h : made r n) : visible r (2*n) := by
  unfold made at h
  induction n generalizing r with
  | zero => exact primaries _ h
  | succ n ih =>
    rw [build] at h
    rw [Nat.mul_succ]
    simp only [List.mem_append] at h
    rcases h with ((a|a)|a)|a
    · exact (ih a).raise (by omega)
    · obtain ⟨p,k,rfl⟩ := List.mem_map.mp a
      exact (ih k).converse.raise (by omega)
    · obtain ⟨p,k,rfl⟩ := List.mem_map.mp a
      exact (ih k).complement.raise (by omega)
    obtain ⟨p,k,m⟩ := List.mem_flatMap.mp a
    obtain ⟨q,g,e⟩ := List.mem_flatMap.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · exact ((ih k).intersection (ih g)).raise (by omega)
    exact (ih k).path (ih g)

theorem room : 2*(budget+8) ≤ depth := by
  rw [depth,seedSize,budget,budgetSize]
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 8*128 ≤ 7228))
  rw [Nat.pow_mul 2 8 128]
  decide
end
end Bindery

/- BinderyAccess -/
namespace Bindery
open Classical
noncomputable section
open Locks

theorem num {x} : weak x x ↔ ∃ j, x = natural j := by
  constructor
  · rintro ⟨i,_,p,_,_⟩
    exact ⟨_,p⟩
  rintro ⟨j,rfl⟩
  exact ⟨j,j,rfl,rfl,Nat.le_refl _⟩

def opens (g : Gate) (n : Nat) :=
  ∀ i j, drawn (fun s =>
    ∃ a b, s i = file a ∧ s j = file b ∧ g a b) n

theorem atNumber (x : Spin) (i : Nat) : unplant x = natural i ↔ x = file i := by
  constructor
  · intro h
    exact (right x).symm.trans (congrArg _ h)
  rintro rfl
  exact back (natural i)

theorem usable {g : Gate} (u : g ∈ authorizations) : opens g (2*budget+2) := by
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp u
  intro i j
  have a := (offsets i i).raise (Nat.zero_le (2*budget))
  have b := (offsets j j).raise (Nat.zero_le (2*budget))
  apply (((simulate (n:=budget) h i j).and a).and (b.raise (Nat.le_succ _))).congr
  intro s
  simp only [num]
  constructor
  · rintro ⟨⟨c,⟨v,x⟩⟩,w,y⟩
    rw [x,y] at c
    exact ⟨v,w,(atNumber _ _).mp x,(atNumber _ _).mp y,c⟩
  rintro ⟨v,w,x,y,c⟩
  have e := (atNumber _ _).mpr x
  have t := (atNumber _ _).mpr y
  exact ⟨⟨by rw [e,t];exact c,_,e⟩,_,t⟩

theorem opens.turn {g n} (u : opens g n) : opens (fun i j => g j i) n := by
  intro i j
  apply (u j i).congr
  intro s
  constructor <;> rintro ⟨a,b,x,y,c⟩ <;> exact ⟨b,a,y,x,c⟩

theorem lookup {p} (h : Spectrum.binary p) : opens p (2*budget+2) := by
  apply usable
  apply extract (n:=expense) _ within
  have a := ((computes.self input).left)
  have b := ((computes.self input).right)
  exact (readBinary h a b).raise (m:=expense) (by unfold expense;omega)
end
end Bindery

/- BinderyCatalogue -/
namespace Bindery
open Classical
noncomputable section
open Locks
attribute [local irreducible] budget

theorem fileOne {i j : Nat} (h : file i = file j) : i = j :=
  natFaithful (injective (x:=natural i) (y:=natural j) h)

def mention (q g : Gate) (i : Nat) := ∃ a b, q i a ∧ g a b

theorem press {g q} (e : Spectrum.binary q) (h : opens g (2*budget+2)) :
    mention q g ∈ catalogues := by
  have d := (((lookup e .a .b).and (h .b .c)).choose .c).choose .b
  obtain ⟨p,s,u⟩ := d.raise (Nat.le_trans (by omega) room)
  refine List.mem_map.mpr ⟨p,s,?_⟩
  funext i
  apply propext
  have t := u (fun _ => file i)
  simp only [driftOther (show Site.a ≠ .c by decide),driftOther (show Site.a ≠ .b by decide),
    driftOther (show Site.b ≠ .c by decide),driftSame] at t
  refine t.trans ?_
  constructor
  · rintro ⟨x,y,⟨j,k,r,h,a⟩,l,m,w,_,b⟩
    rw [← fileOne r,fileOne (h.symm.trans w)] at a
    exact ⟨_,_,a,b⟩
  rintro ⟨j,k,a,b⟩
  exact ⟨file j,file k,⟨i,j,rfl,rfl,a⟩,j,k,rfl,rfl,b⟩

def tranche (f : Nat → Nat) (j : Nat) := f (factorial (j+1))

theorem retained {g f} (e : Spectrum.binary (fun i j => i ≤ tranche f j))
    (h : opens g (2*budget+2)) {k} (w : localTo g k) {x y} (v : g x y) :
    ∀ i, i ≤ tranche f x → listed catalogues i := by
  obtain ⟨m,t⟩ := Distances.finiteRange (tranche f) k
  intro i d
  refine ⟨_,press e h,⟨m,?_⟩,x,y,d,v⟩
  rintro j ⟨a,b,u,z⟩
  exact Nat.lt_of_le_of_lt u (t _ (w _ _ z).1)
end
end Bindery

/- BinderyEdge -/
namespace Bindery
open Classical
noncomputable section
open Locks TreeColors

theorem lastPair {l} (p : 1 < order l) :
    ∃ i j, allowed l i j ∧ order l ≤ factorial (max i j + 1) := by
  obtain ⟨n,w⟩ := limited l
  induction n with
  | zero => exact absurd (upper w) (Nat.not_le.mpr p)
  | succ n ih =>
    by_cases b : limits l n
    · exact ih b
    have v : ∃ i j, allowed l i j ∧ n ≤ max i j := by
      apply Classical.byContradiction
      intro no
      apply b
      intro i j a
      have e : ¬ n ≤ max i j := fun k => no ⟨_,_,a,k⟩
      omega
    obtain ⟨i,j,d,h⟩ := v
    exact ⟨i,j,d,Nat.le_trans (upper w) (ninetySeventhFactor (Nat.succ_le_succ h))⟩

def included (b : List Catalogue) (m : Nat) := ∀ i, i < m → listed b i

theorem reach {f} (e : Spectrum.binary (fun i j => i ≤ tranche f j)) :
    ∃ n, ninetySeventhEntry ≤ n ∧ included catalogues (f n + 1) := by
  have p : 1 < order authorizations :=
    Nat.lt_of_lt_of_le (by decide : 1 < 256) ninetySeventhLarge
  obtain ⟨i,j,⟨g,u,⟨k,w⟩,d⟩,a⟩ := lastPair p
  refine ⟨_,a,?_⟩
  rcases Nat.le_total i j with t|t
  · rw [Nat.max_eq_right t]
    exact fun _ h => retained e (usable u).turn
      (k:=k) (fun x y v => And.symm (w y x v)) d _ (Nat.le_of_lt_succ h)
  rw [Nat.max_eq_left t]
  exact fun _ h => retained e (usable u) w d _ (Nat.le_of_lt_succ h)

theorem copiesAtLeast {b n} (u : included b n) (d : Nat) :
    (d+1)*n ≤ minimum b + 2^d := by
  obtain ⟨a,w⟩ := index b
  have l : n ≤ a.length := by
    rw [← List.length_range (n:=n)]
    exact List.nodup_range.length_le_of_subset
      fun i x => (w.2 _).mpr (u i (List.mem_range.mp x))
  exact Nat.le_trans (Nat.mul_le_mul_left _ l) (floorCost w (optimum _).1 d)
end
end Bindery

/- BinderyUpper -/
namespace Bindery
open Classical
noncomputable section
variable {b : List Catalogue} {a : List Nat} {n k : Nat}

theorem successive (p : 1 ≤ n) : ∃ t, files t = n ∧ copies t ≤ n*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      exact ⟨.single,rfl,by simp [copies]⟩
    obtain ⟨l,x,y⟩ := ih (by omega)
    refine ⟨.fuse l .single,by rw [files,files,x],?_⟩
    rw [copies,copies,x,files,Nat.succ_mul,Nat.mul_succ]
    omega

theorem upper (h : ∀ i, listed b i → i < k) : minimum b ≤ k*k := by
  obtain ⟨a,z⟩ := index b
  have d : a.length ≤ k := by
    rw [← List.length_range (n:=k)]
    exact z.1.length_le_of_subset fun i v => List.mem_range.mpr (h i ((z.2 _).mp v))
  by_cases e : a = []
  · exact Nat.le_trans ((optimum b).2 0 ⟨a,z.1,z.2,.inl ⟨e,rfl⟩⟩) (Nat.zero_le _)
  obtain ⟨t,p,q⟩ := successive (List.length_pos_iff.mpr e)
  exact Nat.le_trans ((optimum b).2 _ ⟨_,z.1,z.2,.inr ⟨_,p,rfl⟩⟩)
    (Nat.le_trans q (Nat.mul_le_mul d d))

theorem forced {d} (u : included b n) (h : 2^d+2 ≤ n) :
    d*2^d + 2*(d+1) ≤ minimum b := by
  have a := Nat.le_trans (Nat.mul_le_mul_left (d+1) h) (copiesAtLeast u d)
  rw [Nat.mul_add,Nat.succ_mul] at a
  omega
end
end Bindery

/- OctaveHeight -/
namespace Octave
open Classical
noncomputable section
open Strata (Update)

def variations : Nat → Update → Update
  | 0 => Spectrum.chorus
  | n+1 => Strata.ring (variations n)

def part (n : Nat) := variations n (Spectrum.chorus Cadence.sweep) Cadence.flight

def tune (p : Nat → Nat) (x : Nat) := part (p x) p x

def height (p : Nat → Nat) (x : Nat) := p (tune (Strata.threshold p) x + 2)

def condition (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ height p (Locks.factorial (j+1))

def limit := height Kinetic.pulse

theorem answers (i j) : (∃ Y, condition Y i j) ↔ i ≤ Bindery.tranche limit j := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Octave

/- HarmonicsOctave -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.lk_factorial {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock Clock)) e (fun _ _ => @Locks.factorial) 550 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h1.here e
    let h8 := h2.with Form.num
    let h9 := h3.under Form.num
    let h10 := Form.num.here h2
    let h20 := ((Gate.l_mul h8).ap (((Gate.l_add h8).ap h10).ap (Gate.nat 1 h8))).ap (h9.ap h10)
    let h23 := ((h3.ap (Gate.nat 0 h2)).test (Gate.nat 1 h2)).and (Form.num.every ((h9.ap (h10.succ)).test h20))
    refine h1.solve h23 ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Locks.factorial.eq_2,b,← h]; rfl
    rintro rfl
    exact ⟨Locks.factorial.eq_1,Locks.factorial.eq_2⟩
  decide

theorem Gate.oc_variations {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) e (fun _ _ => @Octave.variations) 1350 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h5 := Form.num.map (h3.map h3)
    let h6 := e.with h5
    let h7 := h5.here e
    let h13 := h7.under Form.num
    let h14 := Form.num.here h6
    let h21 := Form.num.every ((h13.ap (h14.succ)).test ((Gate.st_ring (h6.with Form.num)).ap (h13.ap h14)))
    refine h5.solve (((h7.ap (Gate.nat 0 h6)).test (Gate.sp_chorus h6)).and h21) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext k
      induction k with
      | zero => exact a.symm
      | succ k h => rw [Octave.variations.eq_2,b,← h]
    rintro rfl
    exact ⟨Octave.variations.eq_1,Octave.variations.eq_2⟩
  decide

theorem Gate.oc_part {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires (wires Clock Clock) (wires Clock Clock)))) e (fun _ _ => @Octave.part) 1610 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h9 := Gate.cad_flight h1
    let h10 := (((Gate.oc_variations h1).ap (Form.num.here e)).ap ((Gate.sp_chorus h1).ap (Gate.cad_sweep h1))).ap h9
    let h11 := Form.num.map Form.num
    exact (Form.num.abstract (h11.map h11) h10)
  decide

theorem Gate.oc_tune {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Octave.tune) 1740 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h6 := (h1.here e).under Form.num
    let h7 := Form.num.here h2
    let h12 := Form.num.abstract Form.num ((((Gate.oc_part (h2.with Form.num)).ap (h6.ap h7)).ap h6).ap h7)
    exact (h1.abstract h1 h12)
  decide

theorem Gate.oc_height {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Octave.height) 1870 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.oc_tune h3).ap ((Gate.st_threshold h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.oc_condition {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Octave.condition Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h22 := (Gate.lk_factorial h4).ap (((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4))
    let h23 := ((Gate.oc_height h4).ap h6).ap h22
    let h24 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h23
    let h28 := Form.num.map Form.truth
    exact (Form.num.abstract h28 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h24))))
  decide
end
end Harmonics

/- OctaveGain -/
namespace Octave
open Classical
noncomputable section
open Strata Chime TreeColors Spectrum

theorem authorized : Spectrum.binary (fun i j => i ≤ Bindery.tranche limit j) :=
  fromBox condition (Harmonics.Gate.oc_condition Harmonics.desk Harmonics.Form.num) _ answers

theorem visible : ∃ n, ninetySeventhEntry ≤ n ∧ Bindery.included Bindery.catalogues (limit n + 1) :=
  Bindery.reach authorized

theorem each (n : Nat) : grows (variations n) := by
  induction n with
  | zero => exact Strata.base
  | succ _ g => exact g.next

theorem stage (n : Nat) : rising (part n) :=
  ((each n).again diagonal.more).rise Cadence.takesOff

theorem transport (n : Nat) : lifts (part n) :=
  ((each n).again diagonal.more).carry Cadence.takesOff Cadence.carries
variable {p : Rate} {x n m : Nat}

theorem leap (n) (t : fast p) (h : 256 ≤ x) : 2*part n p x < part (n+1) p x :=
  (each n).dominates diagonal.more Cadence.takesOff t h (n:=1) (by have := t x h;omega)

theorem ordered (t : fast p) (h : 256 ≤ x) (a : n ≤ m) : part n p x ≤ part m p x := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih <| Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_of_lt (leap k t h))

theorem swift : rising tune := fun p t x h => stage (p x) p t x h

theorem lift : lifts tune := fun p q s t a x y h b =>
  Nat.le_trans (transport _ p q s t a x y h b) (ordered t (Nat.le_trans h b) (a x y h b))

theorem measure : Spectrum.pays (tune (ArrowRows.step (Summit.count Summit.rank97))) limit :=
  Strata.measure.raise lift swift
end
end Octave

/- OctaveVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

theorem ninetyEighthMinimum : Bindery.feasible Bindery.catalogues ninetyEighthEntry ∧
    ∀ n, Bindery.feasible Bindery.catalogues n → ninetyEighthEntry ≤ n :=
  Bindery.optimum _

theorem ninetyEighthExact {b a d} (p : Bindery.names b a) (l : 2^d ≤ a.length)
    (u : a.length ≤ 2^(d+1)) :
    Bindery.minimum b + 2^(d+1) = (d+2)*a.length := Bindery.sharp p l u

theorem ninetyEighthEncoding (s : Bindery.Spin) :
    Bindery.plant (Bindery.unplant s) = s := Bindery.right _

theorem ninetyEighthSeeds : Bindery.seed.length = 7228 := Bindery.seedSize

theorem ninetyEighthInterpreter {n r} (v : Locks.made r n) :
    Bindery.visible r (2*n) := Bindery.simulate v

theorem ninetyEighthFiles : ∃ n, ninetySeventhEntry ≤ n ∧
    Bindery.included Bindery.catalogues (Octave.limit n + 1) := Octave.visible
namespace Summit

def rank98 := Octave.tune (step (count rank97))

theorem cost98 {x} (w : fits x ninetySeventhEntry) :
    let d := step (count rank98) x
    d*2^d + 2*(d+1) ≤ ninetyEighthEntry := by
  obtain ⟨n,a,h⟩ := ninetyEighthFiles
  have e := Octave.measure ⟨w.1,Nat.le_trans w.2 a⟩
  exact Bindery.forced h (Nat.succ_le_succ e)

theorem measured98 {x} (w : fits x ninetySeventhEntry) :
    2^(step (count rank98) x) < ninetyEighthEntry := by
  have h := cost98 w
  let d := step (count rank98) x
  have s : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (rowDoubles rank98 w.1)
  have p : 2^d ≤ d*2^d := Nat.le_mul_of_pos_left _ s
  change d*2^d + 2*(d+1) ≤ ninetyEighthEntry at h
  change 2^d < _
  omega

theorem transfer98 {x} (w : fits x ninetySeventhEntry) :
    fits (step (count rank98) x) ninetyEighthEntry ∧
    step (count rank98) x < ninetyEighthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured98 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank98 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem ninetyEighthJump :
    repeatOp unit (Summit.count Summit.rank98 ninetySeventhEntry) ninetySeventhEntry < ninetyEighthEntry :=
  (Summit.transfer98 ⟨ninetySeventhLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyEighthWins : ninetySeventhEntry < ninetyEighthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetySeventhLarge))
    (Fresh.single ninetySeventhLarge PlotScale.ninetyEighthJump)

theorem ninetyEighthLarge : 256 ≤ ninetyEighthEntry :=
  Nat.le_trans ninetySeventhLarge (Nat.le_of_lt ninetyEighthWins)
end
end TreeColors

/- TicketsWords -/
namespace Tickets
open Classical
noncomputable section

abbrev Word := List Nat

abbrev Language := Word → Prop

def readable (n : Nat) (w : Word) := w.Nodup ∧ ∀ i ∈ w, i < n

def same (L : Language) (u v : Word) :=
  ∀ tail : Word, L (u ++ tail) ↔ L (v ++ tail)

def representatives (L : Language) (r : List Word) :=
  (∀ u, ∃ v ∈ r, same L u v) ∧ r.Pairwise (fun u v => ¬ same L u v)

def memory (n : Nat) :=
  if h : ∃ r, representatives (readable n) r then (choose h).length else 0

abbrev Beacon := Nat → Prop

def delay (f : Beacon) :=
  if h : ∃ t, f t ∧ ∀ j, f j → t ≤ j then choose h else 0

def supply (l : List Beacon) := (l.map delay).foldl max 0
end
end Tickets

/- TicketsNetwork -/
namespace Tickets
open Classical
noncomputable section

abbrev Payload.{i} := (A : Type i) × A

abbrev Letter := Option (Nat × Payload.{4})

inductive completeWord : List Letter → Prop where
  | ink (a) : completeWord [some a]
  | paste {l r} : completeWord l → completeWord r → completeWord (none::(l++r))

abbrev Address := {w // completeWord w}

def ink (k : Nat) (x : Payload.{4}) : Address := ⟨[some (k,x)],.ink _⟩

def paste (l r : Address) : Address :=
  ⟨none::(l.val++r.val),.paste l.property r.property⟩

inductive Axis where
  | north | east | south | west
  deriving DecidableEq

def axes := [Axis.north,.east,.south,.west]

abbrev Cell := Axis → Address

abbrev Lamp := Cell → Prop

def along (i : Axis) (f : Lamp) : Lamp :=
  fun s => ∀ t : Cell, (∀ j, j ≠ i → t j = s j) → ¬ f t

def dark (l : List Lamp) : Lamp := fun s => ∀ f ∈ l, ¬ f s

def masks : List Lamp → List (List Lamp)
  | [] => [[]]
  | a::l => let m := masks l; m ++ m.map (List.cons a)

def wire (l : List Lamp) :=
  l ++ (masks l).map dark ++ axes.flatMap fun i => l.map (along i)

def layers (l : List Lamp) : Nat → List Lamp
  | 0 => l
  | n+1 => wire (layers l n)

abbrev Pattern (A : Type u) := A → Address

def starts {A : Type u} (u v : Pattern A) (i j : Axis) : Lamp :=
  fun s => ∃ t, s i = u t ∧ s j = v t

def panel {A : Type u} (l : List (Pattern A)) : List Lamp :=
  l.flatMap fun f => axes.flatMap fun i => axes.flatMap fun j =>
    l.map fun g => starts f g i j
end
end Tickets

/- TicketsCards -/
namespace Tickets
open Classical
noncomputable section

abbrev wrap.{u} {A : Type u} (a : A) : Payload.{u} := ⟨A,a⟩

/-- One valuation supplies all digits of every address. -/
structure Digits.{i} where
  x : Payload.{i}
  y : Payload.{i}
  tail : List x.1
  output : Type i
  op : x.1 → output
  first : Type i
  second : Type i

structure Valuation where
  l : Address
  r : Address
  m : Nat
  n : Nat
  u : Digits.{0}
  v : Digits.{1}
  w : Digits.{2}
  z : Digits.{3}

def glyph0 (a : Payload.{0}) := ink 0 (wrap (ULift.up.{4} a))

def glyph1 (a : Payload.{1}) := ink 1 (wrap (ULift.up.{4} a))

def glyph2 (a : Payload.{2}) := ink 2 (wrap (ULift.up.{4} a))

def glyph3 (a : Payload.{3}) := ink 3 (wrap (ULift.up.{4} a))

def glyph4 {A : Type 4} (a : A) := ink 4 (wrap a)

def kind0 (A : Type 0) := glyph1 (wrap A)

def kind1 (A : Type 1) := glyph2 (wrap A)

def kind2 (A : Type 2) := glyph3 (wrap A)

def kind3 (A : Type 3) := glyph4 A

def numeral (n : Nat) := glyph0 (wrap n)

abbrev Display := Pattern Valuation

def fixed : List Address :=
  [glyph0 (wrap ()),glyph0 (wrap true),glyph0 (wrap True),
    kind0 Unit,kind0 Bool,kind0 Nat,kind0 Prop,kind1 Type,kind1 Payload.{0},
    kind2 (Type 1),kind2 Payload.{1},kind3 (Type 2),kind3 Payload.{2},numeral 0]

def initial : List Display :=
  [Valuation.l,Valuation.r,fun a => numeral a.m,fun a => numeral a.n,
   fun a => numeral (a.m+1),fun a => numeral (a.m+a.n),fun a => numeral (a.m*a.n)] ++
  fixed.map fun a _ => a

def values.{i} (k : Valuation → Digits.{i})
    (o : Payload.{i} → Address) (t : Type i → Address) (b : Payload.{i} → Address) :
    List Display :=
  [fun a => o (k a).x,fun a => o (k a).y,fun a => t (k a).x.1,fun a => b (k a).x,
   fun a => o (wrap (k a).op),fun a => t (k a).output,
   fun a => o (wrap ((k a).op (k a).x.2)),
   fun a => o (wrap (fun _ : (k a).x.1 => (k a).x.2)),
   fun a => o (wrap ((k a).x.2,(k a).y.2)),
   fun a => o (wrap (k a).tail),fun a => o (wrap ((k a).x.2 :: (k a).tail)),
   fun a => t (k a).first,fun a => t (k a).second,
   fun a => t ((k a).first × (k a).second),fun a => t ((k a).first → (k a).second),
   fun a => t (List (k a).first),fun a => o (wrap ([] : List (k a).first))]

def sky.{i,j} (k : Valuation → Digits.{i}) (v : Payload.{max i j} → Address)
    (t : Type (max i j) → Address) : List Display :=
  [fun a => v (wrap (ULift.up.{j} (k a).x.2)),fun a => t (ULift.{j} (k a).first)]

def deck0 := values Valuation.u glyph0 kind0 (fun x => glyph1 (wrap x)) ++
  sky.{0,0} Valuation.u glyph0 kind0 ++
  sky.{0,1} Valuation.u glyph1 kind1 ++
  sky.{0,2} Valuation.u glyph2 kind2 ++
  sky.{0,3} Valuation.u glyph3 kind3

def deck1 := values Valuation.v glyph1 kind1 (fun x => glyph2 (wrap x)) ++
  sky.{1,1} Valuation.v glyph1 kind1 ++
  sky.{1,2} Valuation.v glyph2 kind2 ++
  sky.{1,3} Valuation.v glyph3 kind3

def deck2 := values Valuation.w glyph2 kind2 (fun x => glyph3 (wrap x)) ++
  sky.{2,2} Valuation.w glyph2 kind2 ++
  sky.{2,3} Valuation.w glyph3 kind3

def deck3 := values Valuation.z glyph3 kind3 glyph4 ++
  sky.{3,3} Valuation.z glyph3 kind3

def cards := initial ++ deck0 ++ deck1 ++ deck2 ++ deck3

def doubles (l : List Display) :=
  l ++ l.flatMap fun a => l.map fun b t => paste (a t) (b t)

def origins := panel (doubles (doubles cards))

/-- One layer for each assignment of a direction to every ordered pair of cards. -/
def height := 4^(cards.length^2)

def start (i : Nat) : Cell := fun _ => numeral i

def schedule := (layers origins height).map fun f i => f (start i)

def total := memory (supply schedule)
end
end Tickets

/- ColorTurnstile -/
namespace TreeColors

noncomputable def ninetyNinthEntry := Tickets.total
end TreeColors

/- TicketsClasses -/
namespace Tickets
open Classical
noncomputable section

def future (L : Language) (u : Word) : Language := fun z => L (u++z)
variable {L : Language} {r s : List Word} {u v : Word} {n : Nat}

theorem same.futureEq (a : same L u v) : future L u = future L v :=
  funext fun z => propext (a z)

theorem representatives.clean (h : representatives L r) :
    (r.map (future L)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp _ h.2
  intro u v a b
  exact a fun z => Iff.of_eq (congrFun b z)

theorem representatives.exactly (h : representatives L r) (k : representatives L s) :
    r.length ≤ s.length := by
  have subset : r.map (future L) ⊆ s.map (future L) := by
    intro p g
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp g
    obtain ⟨v,j,d⟩ := k.1 w
    exact List.mem_map.mpr ⟨_,j,d.futureEq.symm⟩
  simpa using h.clean.length_le_of_subset subset

theorem minimum (h : representatives (readable n) r) : memory n = r.length := by
  have e : ∃ s, representatives (readable n) s := ⟨r,h⟩
  rw [memory,dite_eq_left e]
  exact Nat.le_antisymm ((choose_spec e).exactly h) (h.exactly (choose_spec e))

theorem status (a : same L u v) : L u ↔ L v := by simpa using a []

theorem concatenate : readable n (u++v) ↔
    readable n u ∧ readable n v ∧ ∀ j ∈ u, j ∉ v := by
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨a,b,c⟩ := List.nodup_append.mp h
    exact ⟨⟨a,fun j x => p j (List.mem_append_left _ x)⟩,
      ⟨b,fun j x => p j (List.mem_append_right _ x)⟩,fun j g e => c _ g _ e rfl⟩
  rintro ⟨⟨a,p⟩,⟨b,q⟩,c⟩
  refine ⟨List.nodup_append.mpr ⟨a,b,?_⟩,fun i h =>
    (List.mem_append.mp h).elim (p _) (q _)⟩
  rintro j d _ e rfl
  exact c j d e

def agree (u v : Word) := ∀ j, j ∈ u ↔ j ∈ v

theorem equivalent (p : readable n u) (q : readable n v) :
    same (readable n) u v ↔ agree u v := by
  constructor
  · intro h i
    have t := h [i]
    rw [concatenate,concatenate] at t
    have a : (∀ w : Word, (∀ j ∈ w, j ∉ [i]) ↔ i ∉ w) := by
      intro w
      simp only [List.mem_singleton]
      exact ⟨fun b d => b _ d rfl,fun b j d e => b (e ▸ d)⟩
    rw [a,a] at t
    by_cases g : i < n
    · have r : readable n [i] := by simp [readable,g]
      simp only [p,q,r,true_and] at t
      exact ⟨fun x => Classical.byContradiction fun y => t.mpr y x,
        fun x => Classical.byContradiction fun y => t.mp y x⟩
    exact iff_of_false (fun e => g (p.2 i e)) (fun e => g (q.2 i e))
  intro h w
  rw [concatenate,concatenate]
  exact ⟨fun x => ⟨q,x.2.1,fun j t => x.2.2 j ((h j).mpr t)⟩,
    fun x => ⟨p,x.2.1,fun j t => x.2.2 j ((h j).mp t)⟩⟩
end
end Tickets

/- TicketsPacks -/
namespace Tickets
open Classical
noncomputable section

def choices : Nat → List Word
  | 0 => [[]]
  | n+1 => choices n ++ (choices n).map (List.cons n)
variable {n : Nat} {u v : Word}

theorem count (n) : (choices n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choices,List.length_append,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem sound (a : u ∈ choices n) : readable n u := by
  induction n generalizing u with
  | zero =>
    rw [choices,List.mem_singleton] at a
    simp [a,readable]
  | succ n ih =>
    rw [choices,List.mem_append,List.mem_map] at a
    rcases a with a|⟨v,h,rfl⟩
    · exact ⟨(ih a).1,fun i t => Nat.lt_succ_of_lt ((ih a).2 i t)⟩
    have c := ih h
    exact ⟨List.nodup_cons.mpr ⟨fun z => Nat.lt_irrefl _ (c.2 n z),c.1⟩,
      fun i t => (List.mem_cons.mp t).elim
        (fun q => q.symm ▸ Nat.lt_succ_self n) (fun q => Nat.lt_succ_of_lt (c.2 i q))⟩

theorem complete (n) (w : Word) : ∃ v ∈ choices n, ∀ i, i ∈ v ↔ i < n ∧ i ∈ w := by
  induction n with
  | zero => exact ⟨[],by simp [choices],by simp⟩
  | succ n ih =>
    obtain ⟨v,h,a⟩ := ih
    rw [choices]
    by_cases b : n ∈ w
    · refine ⟨n::v,List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩),?_⟩
      intro i
      rw [List.mem_cons,a]
      by_cases c : i = n
      · subst i
        simp [b]
      exact ⟨fun x => ⟨by omega,(x.resolve_left c).2⟩,fun x => .inr ⟨by omega,x.2⟩⟩
    refine ⟨v,List.mem_append_left _ h,?_⟩
    intro i
    rw [a]
    by_cases c : i = n
    · subst i
      simp [b]
    exact ⟨fun x => ⟨by omega,x.2⟩,fun x => ⟨by omega,x.2⟩⟩

theorem different (n) : (choices n).Pairwise (fun u v => ¬ agree u v) := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices,List.pairwise_append,List.pairwise_map]
    refine ⟨ih,?_,?_⟩
    · apply List.Pairwise.imp_of_mem _ ih
      intro a b x y z e
      apply z
      intro i
      by_cases k : i = n
      · subst i
        exact iff_of_false (fun t => Nat.lt_irrefl _ ((sound x).2 _ t))
          (fun t => Nat.lt_irrefl _ ((sound y).2 _ t))
      simpa only [List.mem_cons,k,false_or] using e i
    intro a x b y e
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp y
    exact Nat.lt_irrefl _ ((sound x).2 n ((e n).mpr List.mem_cons_self))
end
end Tickets

/- TicketsStates -/
namespace Tickets
open Classical
noncomputable section

theorem reject {n} : ¬ readable n [n] := fun z => Nat.lt_irrefl _ (z.2 n List.mem_cons_self)

theorem dead {n u v} (a : ¬readable n u) (b : ¬readable n v) :
    same (readable n) u v := fun _ =>
  iff_of_false (fun e => a (concatenate.mp e).1) (fun e => b (concatenate.mp e).1)

theorem enumeration (n) : representatives (readable n) ([n]::choices n) := by
  constructor
  · intro u
    by_cases h : readable n u
    · obtain ⟨v,g,e⟩ := complete n u
      refine ⟨v,List.mem_cons_of_mem _ g,(equivalent h (sound g)).mpr ?_⟩
      intro i
      rw [e]
      exact ⟨fun x => ⟨h.2 i x,x⟩,And.right⟩
    exact ⟨_,List.mem_cons_self,dead h reject⟩
  rw [List.pairwise_cons]
  exact ⟨fun _ m h => reject ((status h).mpr (sound m)),
    (different n).imp_of_mem fun a b v t => v ((equivalent (sound a) (sound b)).mp t)⟩

theorem exactStates (n : Nat) : memory n = 2^n + 1 := by
  rw [minimum (enumeration n),List.length_cons,count]
end
end Tickets

/- TicketsFeed -/
namespace Tickets
open Classical
noncomputable section
open Locks

def printTree : Object → Address
  | .literal i v => ink i v
  | .pair x y => paste (printTree x) (printTree y)

theorem cancel {x y : Object} {u v : List Letter}
    (p : (printTree x).val ++ u = (printTree y).val ++ v) : x = y ∧ u = v := by
  induction x generalizing u v y with
  | literal i x =>
    cases y with
    | literal => simpa [printTree,ink] using p
    | pair => simp [printTree,ink,paste] at p
  | pair a b left right =>
    cases y with
    | literal => simp [printTree,ink,paste] at p
    | pair c d =>
      simp only [printTree,paste,List.cons_append,List.cons.injEq,List.append_assoc] at p
      obtain ⟨r,q⟩ := left p.2
      obtain ⟨s,t⟩ := right q
      rw [r,s,t]
      exact ⟨rfl,rfl⟩

theorem parses (u : Address) : ∃ x, printTree x = u := by
  obtain ⟨l,w⟩ := u
  induction w with
  | ink a => exact ⟨.literal a.1 a.2,rfl⟩
  | paste _ _ a b =>
    obtain ⟨x,p⟩ := a
    obtain ⟨y,q⟩ := b
    exact ⟨.pair x y,by rw [printTree,p,q]; rfl⟩

def parse (u : Address) := choose (parses u)

theorem code (u : Address) : printTree (parse u) = u := choose_spec (parses _)

theorem original (x : Object) : parse (printTree x) = x :=
  (cancel (u:=[]) (v:=[]) (x:=parse (printTree x)) (y:=x) (by rw [code])).1

def write (x : Bindery.Spin) := printTree (Bindery.unplant x)

def read (c : Address) := Bindery.plant (parse c)

@[simp] theorem readWrite (x) : read (write x) = x := by
  rw [read,write,original,Bindery.right]

@[simp] theorem writeRead (x) : write (read x) = x := by
  rw [read,write,Bindery.back,code]

theorem writeJoin (x y) :
    write (Bindery.join x y) = paste (write x) (write y) := by
  have h : Bindery.join x y = Bindery.plant (.pair (Bindery.unplant x) (Bindery.unplant y)) := by
    rw [Bindery.plant,Bindery.right,Bindery.right]
  rw [write,h,Bindery.back,printTree]
  rfl

theorem readNumber (i) : read (numeral i) = Bindery.file i := by
  change read (printTree (natural i)) = _
  rw [read,original]
  rfl
end
end Tickets

/- TicketsMask -/
namespace Tickets
open Classical
noncomputable section

theorem filterMask (s : List Lamp) (p : Lamp → Prop) :
    s.filter (fun f => decide (p f)) ∈ masks s := by
  induction s with
  | nil => exact List.mem_cons_self
  | cons a s ih =>
    rw [masks,List.filter_cons]
    by_cases t : p a
    · simp only [t,decide_true,ite_true]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    simp only [t,decide_false,Bool.false_eq_true,ite_false]
    exact List.mem_append_left _ ih

theorem axis (i : Axis) : i ∈ axes := by cases i <;> simp [axes]

def lit (f : Lamp) (n : Nat) := f ∈ layers origins n
variable {n m : Nat} {f g : Lamp}

theorem lit.raise (u : lit f n) (e : n ≤ m) : lit f m := by
  unfold lit at *
  induction e with
  | refl => exact u
  | step _ t =>
    rw [layers,wire]
    exact List.mem_append_left _ (List.mem_append_left _ t)

theorem lit.congr (u : lit f n) (e : ∀ c, f c ↔ g c) : lit g n :=
  (show f = g from funext fun c => propext (e c)) ▸ u

theorem lit.off (u : lit f n) (i : Axis) : lit (along i f) (n+1) := by
  rw [lit,layers,wire]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,axis i,List.mem_map.mpr ⟨_,u,rfl⟩⟩)

theorem inhibit {A : Type u} {F : A → Lamp} (u : ∀ a, lit (F a) n) :
    lit (fun c => ∀ a, ¬ F a c) (n+1) := by
  let pick := fun f => ∃ a, F a = f
  have e := filterMask (layers origins n) pick
  have d : lit (dark ((layers origins n).filter (fun f => decide (pick f)))) (n+1) := by
    rw [lit,layers,wire]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,e,rfl⟩))
  apply d.congr
  intro c
  constructor
  · intro h a
    exact h _ (List.mem_filter.mpr ⟨u a,decide_eq_true ⟨a,rfl⟩⟩)
  intro h g w
  obtain ⟨a,rfl⟩ := of_decide_eq_true (List.mem_filter.mp w).2
  exact h a

theorem lit.neg (u : lit f n) : lit (fun c => ¬ f c) (n+1) :=
  (inhibit (A:=Unit) (F:=fun _ => f) (fun _ => u)).congr fun _ => ⟨fun h => h (),fun h _ => h⟩

theorem any {A : Type u} {F : A → Lamp} (u : ∀ a, lit (F a) n) :
    lit (fun c => ∃ a, F a c) (n+2) :=
  (inhibit u).neg.congr fun _ => by simp
end
end Tickets

/- TicketsMatch -/
namespace Tickets
open Classical
noncomputable section

def alike (n : Nat) (s t : Cell) := ∀ f, lit f n → (f s ↔ f t)
variable {s t x : Cell} {n m : Nat}

theorem alike.less (h : alike n s t) (w : m ≤ n) : alike m s t :=
  fun f a => h f (a.raise w)

theorem alike.back (h : alike n s t) : alike n t s := fun f a => (h f a).symm

theorem isolate (n : Nat) (s : Cell) : lit (alike n s) (n+2) := by
  let U := {f : Lamp // lit f n}
  let diff : U → Lamp := fun f t => ¬ (f.val s ↔ f.val t)
  have ready : ∀ f, lit (diff f) (n+1) := by
    intro f
    by_cases h : f.val s
    · exact f.property.neg.congr fun _ => by simp [diff,h]
    exact (f.property.raise (Nat.le_succ _)).congr fun _ => by simp [diff,h]
  apply (inhibit ready).congr
  intro t
  constructor
  · intro a f v
    exact Classical.byContradiction (a ⟨_,v⟩)
  exact fun a f v => v (a f.val f.property)

theorem detect {P : Lamp} (h : ∀ s t, alike n s t → P s → P t) : lit P (n+4) := by
  let C := {s // P s}
  apply (any (A:=C) (F:=fun x => alike n x.val) (fun x => isolate n x.val)).congr
  intro s
  exact ⟨fun ⟨x,u⟩ => h _ _ u x.property,fun e => ⟨⟨s,e⟩,fun _ _ => Iff.rfl⟩⟩

def aligned (i : Axis) (s x : Cell) := ∀ j, j ≠ i → x j = s j

theorem alike.matchMove (h : alike (n+3) s t) {i : Axis} (w : aligned i s x) :
    ∃ y, aligned i t y ∧ alike n x y := by
  apply Classical.byContradiction
  intro no
  have darkT : along i (alike n x) t := fun y g a => no ⟨y,g,a⟩
  have darkS := (h _ ((isolate n x).off i)).mpr darkT
  exact darkS _ w (fun _ _ => Iff.rfl)
end
end Tickets

/- TicketsLine -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Spin Site Setting Energy)

def layout (p : Site → Axis) := ∀ i j, p i = p j → i = j

def project (p : Site → Axis) (s : Cell) : Setting := fun j => read (s (p j))

def fill (s : Cell) (i : Axis) (x : Address) : Cell := fun j => if j = i then x else s j

def measured (e : Energy) (n : Nat) :=
  ∀ p, layout p → ∀ s t, alike n s t → e (project p s) = e (project p t)
variable {n m : Nat} {s t : Cell} {p : Site → Axis} {i : Site} {e g : Energy}

theorem changeFrame (v : layout p) (x : Spin) :
    project p (fill s (p i) (write x)) = Bindery.drift i (project p s) x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [project,fill,Bindery.drift]
  have k : p j ≠ p i := fun t => h (v _ _ t)
  simp [project,fill,Bindery.drift,k,h]

theorem aligned.projected {x : Cell} (v : layout p) (u : aligned (p i) t x) :
    project p x = Bindery.drift i (project p t) (read (x (p i))) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [project,Bindery.drift]
  have k := u (p j) (fun e => h (v _ _ e))
  simp [project,k,Bindery.drift,h]

theorem measured.increase (b : measured e n) (w : n ≤ m) : measured e m :=
  fun p v s t h => b p v s t (h.less w)

theorem measured.lower (b : measured e n) (i : Site) (v : layout p) (h : alike (n+3) s t) :
    Bindery.relax i e (project p t) ≤ Bindery.relax i e (project p s) := by
  let cost := fun z y => e (Bindery.drift i (project p z) y)
  obtain ⟨x,a⟩ := (Bindery.attains (cost s) (Bindery.file 0)).1
  have step : aligned (p i) s (fill s (p i) (write x)) := by
    intro j d
    simp [fill,d]
  obtain ⟨y,r,u⟩ := h.matchMove step
  have m := b _ v _ _ u
  rw [changeFrame v,aligned.projected v r] at m
  change Bindery.low (cost t) ≤ Bindery.low (cost s)
  rw [← a]
  exact Nat.le_trans ((Bindery.attains (cost t) (Bindery.file 0)).2 _) (Nat.le_of_eq m.symm)

theorem measured.minimize (b : measured e n) (i : Site) : measured (Bindery.relax i e) (n+3) :=
  fun _ v _ _ h => Nat.le_antisymm (b.lower i v h.back) (b.lower i v h)
end
end Tickets

/- TicketsPanel -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Spin Site Energy)
universe u

def enters (r : Display) := r ∈ doubles (doubles cards)

def models {A : Type u} (l : List (A → Spin)) :=
  ∃ π : Valuation → A, (∀ a, ∃ t, π t = a) ∧
    ∀ f ∈ l, enters (fun t => write (f (π t)))

theorem panelLamp {r v : Display} (h : enters r) (k : enters v) (i j) :
    lit (starts r v i j) 0 := by
  exact List.mem_flatMap.mpr ⟨r,h,List.mem_flatMap.mpr ⟨i,axis i,
    List.mem_flatMap.mpr ⟨j,axis j,List.mem_map.mpr ⟨v,k,rfl⟩⟩⟩⟩
variable {A : Type u} {l : List (A → Spin)} {f g : A → Spin} {s t : Cell}

def agreesAt (f g : A → Spin) (i j : Axis) (s : Cell) :=
  ∃ a, read (s i) = f a ∧ read (s j) = g a

theorem models.together (d : models l) (a : f ∈ l) (b : g ∈ l) (i j : Axis) :
    lit (agreesAt f g i j) 0 := by
  obtain ⟨π,p,e⟩ := d
  apply (panelLamp (e _ a) (e _ b) i j).congr
  intro s
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨π x,by rw [h,readWrite],by rw [k,readWrite]⟩
  rintro ⟨x,h,k⟩
  obtain ⟨t,rfl⟩ := p x
  exact ⟨t,by dsimp; rw [← h,writeRead],by dsimp; rw [← k,writeRead]⟩

theorem models.imitate (d : models l) (a : f ∈ l) (b : g ∈ l) (i j)
    (h : alike 0 s t) (x : A) :
    ∃ y, (read (s i) = f x → read (t i) = f y) ∧ (read (s j) = g x → read (t j) = g y) := by
  by_cases l : read (s i) = f x
  · by_cases r : read (s j) = g x
    · obtain ⟨y,u,v⟩ := (h _ (d.together a b i j)).mp ⟨x,l,r⟩
      exact ⟨_,fun _ => u,fun _ => v⟩
    obtain ⟨y,u,_⟩ := (h _ (d.together a a i i)).mp ⟨x,l,l⟩
    exact ⟨y,fun _ => u,fun e => absurd e r⟩
  by_cases r : read (s j) = g x
  · obtain ⟨y,u,_⟩ := (h _ (d.together b b j j)).mp ⟨x,r,r⟩
    exact ⟨y,fun e => absurd e l,fun _ => u⟩
  exact ⟨x,fun e => absurd e l,fun e => absurd e r⟩

theorem lessMiss {x y z w} (p : x = y → z = w) :
    Bindery.miss z w ≤ Bindery.miss x y := by
  unfold Bindery.miss
  split <;> split <;> first | omega | contradiction | solve_by_elim

theorem models.less (d : models l) (o : A) (a : f ∈ l) (b : g ∈ l)
    (i j : Site) (p : Site → Axis) (h : alike 0 s t) :
    Bindery.test f g i j (project p t) ≤ Bindery.test f g i j (project p s) := by
  let C := fun (s : Cell) x => Bindery.miss (read (s (p i))) (f x) + Bindery.miss (read (s (p j))) (g x)
  obtain ⟨x,r⟩ := (Bindery.attains (C s) o).1
  obtain ⟨y,l,k⟩ := d.imitate a b (p i) (p j) h x
  change Bindery.low (C t) ≤ Bindery.low (C s)
  rw [← r]
  exact Nat.le_trans ((Bindery.attains (C t) o).2 y) (Nat.add_le_add (lessMiss l) (lessMiss k))
end
end Tickets

/- TicketsCoverage -/
namespace Tickets
open Classical
noncomputable section
universe u
open Bindery (Energy Spin)

def observed (l : List Energy) := ∀ f ∈ l, measured f 0

theorem models.sufficient {A : Type u} {l : List (A → Spin)} (d : models l) (o : A) :
    observed (Bindery.sheet l) := by
  intro v h
  obtain ⟨f,x,g⟩ := List.mem_flatMap.mp h
  obtain ⟨q,y,r⟩ := List.mem_flatMap.mp g
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp r
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact fun p _ _ _ h => Nat.le_antisymm (d.less o x y i j p h.back) (d.less o x y i j p h)

theorem observed.both {l r} (h : observed l) (q : observed r) : observed (l++r) :=
  fun _ m => (List.mem_append.mp m).elim (h _) (q _)

def has (d : List Display) := d ⊆ cards

theorem has.left {l r} (h : has (l++r)) : has l := fun _ u => h (List.mem_append_left _ u)

theorem has.right {l r} (h : has (l++r)) : has r := fun _ u => h (List.mem_append_right _ u)

theorem allCards : has cards := fun _ h => h

theorem early : has initial := allCards.left.left.left.left

theorem slot0 : has deck0 := allCards.left.left.left.right

theorem slot1 : has deck1 := allCards.left.left.right

theorem slot2 : has deck2 := allCards.left.right

theorem slot3 : has deck3 := allCards.right

theorem keep {f l} (a : f ∈ l) : f ∈ doubles l := List.mem_append_left _ a

theorem combine {f g : Display} {l} (a : f ∈ l) (b : g ∈ l) :
    (fun t => paste (f t) (g t)) ∈ doubles l :=
  List.mem_append_right _ <| List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,rfl⟩⟩

theorem single {f} (h : f ∈ cards) : enters f := keep (keep h)

theorem join {f g : Valuation → Spin} (h : (fun t => write (f t)) ∈ cards)
    (k : (fun t => write (g t)) ∈ cards) :
    enters (fun t => write (Bindery.join (f t) (g t))) := by
  simp only [writeJoin]
  exact keep (combine h k)

theorem triple {f g h : Valuation → Spin} (u : (fun t => write (f t)) ∈ cards)
    (v : (fun t => write (g t)) ∈ cards) (w : (fun t => write (h t)) ∈ cards) :
    enters (fun t => write (Bindery.join (f t) (Bindery.join (g t) (h t)))) := by
  simp only [writeJoin]
  exact combine (keep u) (combine v w)
end
end Tickets

/- TicketsDigits -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Spin)
universe u v

theorem leaf (i x) : write (.root i x []) = ink i x := by
  change write (Bindery.plant (.literal i x)) = _
  rw [write,Bindery.back]
  rfl

def pad.{i} : Digits.{i} :=
  ⟨Bindery.point,Bindery.point,[],_,id,Bindery.point.1,Bindery.point.1⟩

def blank : Valuation := ⟨numeral 0,numeral 0,0,0,pad,pad,pad,pad⟩

def onto {A : Type u} (k : Valuation → A) := ∀ x, ∃ t, k t = x

theorem onto0 : onto Valuation.u := fun x => ⟨{blank with u:=x},rfl⟩

theorem onto1 : onto Valuation.v := fun x => ⟨{blank with v:=x},rfl⟩

theorem onto2 : onto Valuation.w := fun x => ⟨{blank with w:=x},rfl⟩

theorem onto3 : onto Valuation.z := fun x => ⟨{blank with z:=x},rfl⟩
variable {k : Valuation → Digits.{u}}

def splice (k : Valuation → Digits.{u}) (t : Valuation) : Bindery.Row.{u} :=
  ⟨(k t).x,(k t).output,(k t).op,(k t).tail⟩

theorem onto.row (a : onto k) : onto (splice k) := by
  rintro ⟨x,B,f,l⟩
  obtain ⟨t,w⟩ := a ⟨x,x,l,B,f,x.1,x.1⟩
  exact ⟨t,by rw [splice,w]⟩

theorem onto.types (a : onto k) : onto (fun t => ((k t).first,(k t).second)) := by
  rintro ⟨A,B⟩
  obtain ⟨t,w⟩ := a {pad with first:=A,second:=B}
  exact ⟨t,by dsimp only; rw [w]⟩

theorem onto.pair (a : onto k) : onto (fun t => ((k t).x,(k t).y)) := by
  rintro ⟨x,y⟩
  obtain ⟨t,w⟩ := a ⟨x,y,[],_,id,x.1,y.1⟩
  exact ⟨t,by dsimp only; rw [w]⟩

theorem onto.first (a : onto k) : onto (fun t => (k t).first) := by
  intro A
  obtain ⟨t,w⟩ := a {pad with first:=A}
  exact ⟨t,by dsimp only; rw [w]⟩

theorem onto.item (a : onto k) : onto (fun t => (k t).x) := by
  intro x
  obtain ⟨t,w⟩ := a ⟨x,x,[],_,id,x.1,x.1⟩
  exact ⟨t,by dsimp only; rw [w]⟩

def supplies (k : Valuation → Digits.{u}) (a : Payload.{u} → Spin)
    (t : Type u → Spin) (b : Payload.{u} → Spin) :=
  has (values k (write ∘ a) (write ∘ t) (write ∘ b))
end
end Tickets

/- TicketsTables -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Spin)
universe u
variable {k : Valuation → Digits.{u}} {a b : Payload.{u} → Spin} {t : Type u → Spin}

theorem data (q : onto k) (h : supplies k a t b) :
    observed (Bindery.readings a t b) := by
  unfold Bindery.readings
  refine .both (.both (models.sufficient ?_ (splice k blank))
    (models.sufficient ?_ ((k blank).first,(k blank).second)))
    (models.sufficient ?_ ((k blank).x,(k blank).y))
  · refine ⟨splice k,q.row,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      dsimp only [splice]
      first | apply triple | apply join | apply single
    all_goals
      apply h
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · refine ⟨_,q.types,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      dsimp only
      first | apply join | apply single
    all_goals
      apply h
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · refine ⟨_,q.pair,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    all_goals
      dsimp only
      first | apply join | apply single
    all_goals
      apply h
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
end
end Tickets

/- TicketsSky -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Spin)

theorem lifts.{i,j} {k : Valuation → Digits.{i}} {a b : Payload.{i} → Spin}
    {t : Type i → Spin} (q : onto k) (h : supplies k a t b)
    (x : Payload.{max i j} → Spin) (y : Type (max i j) → Spin)
    (r : has (sky.{i,j} k (write ∘ x) (write ∘ y))) :
    observed (Bindery.view.{i,j} a t x y) := by
  unfold Bindery.view
  refine .both (models.sufficient ?_ (k blank).x) (models.sufficient ?_ (k blank).first)
  · refine ⟨_,q.item,?_⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact single (h List.mem_cons_self)
    exact single (r List.mem_cons_self)
  refine ⟨_,q.first,?_⟩
  intro f m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · apply single
    apply h
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  exact single (r (List.mem_cons_of_mem _ List.mem_cons_self))

theorem glyphAt0 : write ∘ Bindery.spot0 = glyph0 := funext fun _ => leaf _ _

theorem kindAt0 : write ∘ Bindery.tag0 = kind0 := funext fun _ => leaf _ _

theorem given0 : supplies Valuation.u Bindery.spot0 Bindery.tag0
    (fun x => Bindery.spot1 (Bindery.unitOf x)) := by
  unfold supplies
  rw [glyphAt0,kindAt0,show write ∘ (fun x : Payload.{0} => Bindery.spot1 (Bindery.unitOf x)) =
    (fun x => glyph1 (wrap x)) from funext fun _ => leaf _ _]
  exact slot0.left.left.left.left

theorem glyphAt1 : write ∘ Bindery.spot1 = glyph1 := funext fun _ => leaf _ _

theorem kindAt1 : write ∘ Bindery.tag1 = kind1 := funext fun _ => leaf _ _

theorem given1 : supplies Valuation.v Bindery.spot1 Bindery.tag1
    (fun x => Bindery.spot2 (Bindery.unitOf x)) := by
  unfold supplies
  rw [glyphAt1,kindAt1,show write ∘ (fun x : Payload.{1} => Bindery.spot2 (Bindery.unitOf x)) =
    (fun x => glyph2 (wrap x)) from funext fun _ => leaf _ _]
  exact slot1.left.left.left

theorem glyphAt2 : write ∘ Bindery.spot2 = glyph2 := funext fun _ => leaf _ _

theorem kindAt2 : write ∘ Bindery.tag2 = kind2 := funext fun _ => leaf _ _

theorem given2 : supplies Valuation.w Bindery.spot2 Bindery.tag2
    (fun x => Bindery.spot3 (Bindery.unitOf x)) := by
  unfold supplies
  rw [glyphAt2,kindAt2,show write ∘ (fun x : Payload.{2} => Bindery.spot3 (Bindery.unitOf x)) =
    (fun x => glyph3 (wrap x)) from funext fun _ => leaf _ _]
  exact slot2.left.left

theorem glyphAt3 : write ∘ Bindery.spot3 = glyph3 := funext fun _ => leaf _ _

theorem kindAt3 : write ∘ Bindery.tag3 = kind3 := funext fun _ => leaf _ _

theorem given3 : supplies Valuation.z Bindery.spot3 Bindery.tag3
    Bindery.top := by
  unfold supplies
  rw [glyphAt3,kindAt3,show write ∘ (Bindery.top (A:=Payload.{3})) =
    glyph4 from funext fun _ => leaf _ _]
  exact slot3.left
end
end Tickets

/- TicketsAcross -/
namespace Tickets
open Classical
noncomputable section

theorem level0 : observed Bindery.level0 := by
  unfold Bindery.level0
  refine .both ?_ (lifts.{0,3} onto0 given0 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot0.right))
  refine .both ?_ (lifts.{0,2} onto0 given0 Bindery.spot2 Bindery.tag2 (by
    rw [glyphAt2,kindAt2]
    exact slot0.left.right))
  refine .both ?_ (lifts.{0,1} onto0 given0 Bindery.spot1 Bindery.tag1 (by
    rw [glyphAt1,kindAt1]
    exact slot0.left.left.right))
  refine .both ?_ (lifts.{0,0} onto0 given0 Bindery.spot0 Bindery.tag0 (by
    rw [glyphAt0,kindAt0]
    exact slot0.left.left.left.right))
  exact data onto0 given0

theorem level1 : observed Bindery.level1 := by
  unfold Bindery.level1
  refine .both ?_ (lifts.{1,3} onto1 given1 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot1.right))
  refine .both ?_ (lifts.{1,2} onto1 given1 Bindery.spot2 Bindery.tag2 (by
    rw [glyphAt2,kindAt2]
    exact slot1.left.right))
  refine .both ?_ (lifts.{1,1} onto1 given1 Bindery.spot1 Bindery.tag1 (by
    rw [glyphAt1,kindAt1]
    exact slot1.left.left.right))
  exact data onto1 given1

theorem level2 : observed Bindery.level2 := by
  unfold Bindery.level2
  refine .both ?_ (lifts.{2,3} onto2 given2 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot2.right))
  refine .both ?_ (lifts.{2,2} onto2 given2 Bindery.spot2 Bindery.tag2 (by
    rw [glyphAt2,kindAt2]
    exact slot2.left.right))
  exact data onto2 given2

theorem level3 : observed Bindery.level3 := by
  unfold Bindery.level3
  refine .both ?_ (lifts.{3,3} onto3 given3 Bindery.spot3 Bindery.tag3 (by
    rw [glyphAt3,kindAt3]
    exact slot3.right))
  exact data onto3 given3
end
end Tickets

/- TicketsBasics -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Spin)

theorem written (i) : write (Bindery.file i) = numeral i := leaf _ _

theorem assigned : observed Bindery.scales := by
  unfold Bindery.scales
  refine .both (.both (models.sufficient ?_ (Bindery.file 0))
      (models.sufficient ?_ (Bindery.file 0,Bindery.file 0))) (models.sufficient ?_ (0,0))
  · refine ⟨fun t => read t.l,fun z => ⟨{blank with l:=write z},readWrite z⟩,?_⟩
    intro f u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [id_eq,writeRead]
      exact single (early.left List.mem_cons_self)
    all_goals
      apply single
      apply early.right
      apply List.mem_map.mpr
      refine ⟨_,?_,rfl⟩
    all_goals
      simp only [fixed,Bindery.file,Bindery.spot0,Bindery.spot1,Bindery.spot2,Bindery.spot3,Bindery.top,leaf]
      repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  · refine ⟨fun t => (read t.l,read t.r),?_,?_⟩
    · rintro ⟨x,y⟩
      exact ⟨{blank with l:=write x,r:=write y},by simp⟩
    intro f u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl
    · simp only [writeRead]
      exact single (early.left List.mem_cons_self)
    · simp only [writeRead]
      exact single (early.left (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [writeJoin,writeRead]
    exact keep (combine (early.left List.mem_cons_self)
      (early.left (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨fun t => (t.m,t.n),?_,?_⟩
  · rintro ⟨x,y⟩
    exact ⟨{blank with m:=x,n:=y},rfl⟩
  intro f u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [written]
    apply single
    apply early.left
    repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem
end
end Tickets

/- TicketsAll -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Energy)

theorem seedRead : observed Bindery.seed := by
  intro f u
  rcases List.mem_cons.mp u with rfl|v
  · exact fun _ _ _ _ _ => rfl
  exact ((((assigned.both level0).both level1).both level2).both level3) _ v

theorem translation {n} {f : Energy} (v : f ∈ Bindery.nest Bindery.seed n) :
    measured f (3*n) := by
  induction n generalizing f with
  | zero => exact seedRead _ v
  | succ n ih =>
    rw [Bindery.nest,Bindery.extend] at v
    rw [Nat.mul_succ]
    rcases List.mem_append.mp v with a|a
    · rcases List.mem_append.mp a with b|b
      · exact (ih b).increase (by omega)
      obtain ⟨i,_,m⟩ := List.mem_flatMap.mp b
      obtain ⟨t,q,rfl⟩ := List.mem_map.mp m
      exact (ih q).minimize i
    obtain ⟨p,b,r⟩ := List.mem_flatMap.mp a
    obtain ⟨q,c,w⟩ := List.mem_flatMap.mp r
    have z : 3*n ≤ 3*n+3 := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl
    · intro x l s t h
      rw [Bindery.add,Bindery.add,(ih b) x l s t (h.less z),(ih c) x l s t (h.less z)]
    intro x l s t h
    rw [Bindery.cut,Bindery.cut,(ih b) x l s t (h.less z),(ih c) x l s t (h.less z)]

def represents (P : Bindery.Setting → Prop) (n : Nat) :=
  ∀ p, layout p → lit (fun s => P (project p s)) n

theorem express {P n} (h : Bindery.drawn P n) : represents P (3*n+4) := by
  obtain ⟨e,a,b⟩ := h
  intro p v
  apply detect
  intro s t h q
  exact (b _).mp ((translation a p v s t h) ▸ (b _).mpr q)

theorem cardsSize : cards.length = 109 := by
  simp only [cards,initial,fixed,deck0,deck1,deck2,deck3,values,sky,List.length_map,
    List.length_cons,List.length_nil,List.length_append]
end
end Tickets

/- TicketsBatch -/
namespace Tickets
open Classical
noncomputable section
open Bindery (Site Spin)
open Axis

def outer : Site → Axis
  | .a => north
  | .b => east
  | .c => south

def inner : Site → Axis
  | .a => east
  | .b => south
  | .c => west

theorem arrangement : layout outer := by
  intro i j
  cases i <;> cases j <;> simp [outer]

theorem rear : layout inner := by
  intro i j
  cases i <;> cases j <;> simp [inner]

def batch (s : Cell) (x : Spin) :=
  fill (fill (fill s east (write x)) south (write x)) west (write x)

theorem batchView (s x) : project inner (batch s x) = fun _ => x := by
  funext i
  cases i <;> simp [project,batch,fill,inner]

theorem batchFixed (s x) : batch s x north = s north := by simp [batch,fill]

theorem fillAligned (i x s) : aligned i s (fill s i x) := by
  intro j u
  simp [fill,u]
variable {n : Nat} {s t : Cell}

theorem alike.line (h : alike n s t) (i j : Axis) (e : s i = s j) : t i = t j := by
  have l := h.less (Nat.zero_le _)
  have d : enters Valuation.l := single (early.left List.mem_cons_self)
  obtain ⟨z,p,q⟩ := (l _ (panelLamp d d i j)).mp ⟨{blank with l:=s i},rfl,e.symm⟩
  exact p.trans q.symm

theorem alike.copy (h : alike (n+9) s t) (x : Spin) :
    ∃ y, alike n (batch s x) y ∧ y north = t north ∧
      project inner y = fun _ => read (y east) := by
  obtain ⟨p,r,a⟩ := h.matchMove (n:=n+6) (fillAligned east (write x) _)
  obtain ⟨q,b,c⟩ := a.matchMove (n:=n+3) (fillAligned south (write x) _)
  obtain ⟨y,d,e⟩ := c.matchMove (n:=n) (fillAligned west (write x) _)
  refine ⟨y,e,?_,?_⟩
  · exact (d north (by decide)).trans ((b north (by decide)).trans (r north (by decide)))
  have u := e.line south east (by simp [fill])
  have v := e.line west east (by simp [fill])
  funext j
  cases j <;> simp [project,inner,u,v]
end
end Tickets

/- TicketsWindow -/
namespace Tickets
open Classical
noncomputable section
open Bindery (file)
open Axis
attribute [local irreducible] Bindery.depth Locks.budget

def work := 3*Bindery.depth+4

theorem capacity {n m} (w : n + 5 ≤ 2*m) : 3*2^n+4+9+4+1 ≤ 4^m := by
  have e : 0 < 2^n := Nat.pow_pos (by decide)
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) w
  rw [Nat.pow_add,Nat.pow_mul] at h
  change 2^n * 32 ≤ 4^m at h
  omega

set_option exponentiation.threshold 12000 in
theorem space : work + 9 + 4 + 1 ≤ height := by
  rw [work,height,cardsSize,Bindery.depth,Bindery.seedSize]
  exact capacity (n:=7228) (m:=109^2) (by decide)

def watch (q : Locks.Gate) (P : Bindery.Catalogue) (s : Cell) :=
  ∃ i j, read (s north) = file i ∧ q i j ∧ P j

theorem window {q P} (u : Spectrum.binary q) (a : P ∈ Bindery.catalogues) :
    lit (watch q P) (work+9+4) := by
  obtain ⟨cost,b,rfl⟩ := List.mem_map.mp a
  have h := express (Bindery.lookup u .a .b) outer arrangement
  have k : 3*(2*Locks.budget+2)+4 ≤ work := by
    have z := Bindery.room
    unfold work
    omega
  apply detect
  intro s t e
  rintro ⟨i,j,v,p,l⟩
  obtain ⟨y,d,m,r⟩ := e.copy (file j)
  have acts := (d _ (h.raise k)).mp
    ⟨i,j,by simp [project,outer,batchFixed,v],by simp [project,outer,batch,fill],p⟩
  obtain ⟨a,z,f,g,w⟩ := acts
  change read (y north) = file a at f
  change read (y east) = file z at g
  have matching := translation b inner rear _ _ (d.less (show 3*Bindery.depth ≤ work from by
    unfold work;omega))
  rw [batchView,r,g] at matching
  exact ⟨a,z,m ▸ f,w,matching.symm.trans l⟩

theorem broadcast {q P} (u : Spectrum.binary q) (a : P ∈ Bindery.catalogues) :
    (fun i => ¬ ∃ j, q i j ∧ P j) ∈ schedule := by
  refine List.mem_map.mpr ⟨_,(window u a).neg.raise space,?_⟩
  funext i
  apply propext
  apply not_congr
  constructor
  · rintro ⟨x,j,v,w,t⟩
    change read (numeral i) = file x at v
    rw [readNumber] at v
    exact ⟨j,Bindery.fileOne v ▸ w,t⟩
  rintro ⟨j,w,t⟩
  exact ⟨i,j,readNumber i,w,t⟩
end
end Tickets

/- TicketsDelay -/
namespace Tickets
open Classical
noncomputable section
variable {f : Beacon} {t : Nat}

theorem firstFlash (h : f t) : f (delay f) ∧ ∀ i, f i → delay f ≤ i := by
  have proof : ∃ t, f t ∧ ∀ i, f i → t ≤ i := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases e : ∃ j, j < t ∧ f j
      · obtain ⟨j,r,p⟩ := e
        exact ih _ r p
      exact ⟨t,h,fun i a => Nat.le_of_not_lt fun b => e ⟨i,b,a⟩⟩
  rw [delay,dite_eq_left proof]
  exact choose_spec proof

theorem noFlash (h : ∀ t, ¬ f t) : delay f = 0 := by
  rw [delay,dite_eq_right]
  exact fun ⟨t,p,_⟩ => h t p

theorem readMax (l : List Nat) (x : Nat) :
    (l.foldl max x = x ∨ l.foldl max x ∈ l) ∧
    x ≤ l.foldl max x ∧ ∀ y ∈ l, y ≤ l.foldl max x := by
  induction l generalizing x with
  | nil => simp
  | cons z l ih =>
    obtain ⟨d,e,g⟩ := ih (max x z)
    rw [List.foldl_cons]
    refine ⟨?_,by omega,?_⟩
    · rcases d with d|d
      · rw [d]
        rcases Nat.le_total x z with k|k
        · rw [Nat.max_eq_right k]
          exact .inr List.mem_cons_self
        rw [Nat.max_eq_left k]
        exact .inl rfl
      exact .inr (List.mem_cons_of_mem _ d)
    intro y h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    exact g _ h

theorem available {l : List Beacon} (h : f ∈ l) : delay f ≤ supply l :=
  (readMax (l.map delay) 0).2.2 _ (List.mem_map.mpr ⟨f,h,rfl⟩)

theorem longest {l} (h : 0 < supply l) : ∃ f ∈ l, f (supply l) ∧ ∀ t, f t → supply l ≤ t := by
  have e := (readMax (l.map delay) 0).1.resolve_left (Nat.ne_of_gt h)
  obtain ⟨g,m,v⟩ := List.mem_map.mp e
  by_cases b : ∃ t, g t
  · obtain ⟨t,k⟩ := b
    refine ⟨g,m,?_⟩
    change delay g = supply l at v
    rw [← v]
    exact firstFlash k
  exact absurd ((noFlash (f:=g) fun t r => b ⟨t,r⟩).symm.trans v) (Nat.ne_of_lt h)
end
end Tickets

/- TicketsMax -/
namespace Tickets
open Classical
noncomputable section
open TreeColors
attribute [local irreducible] Bindery.catalogues schedule

theorem highFile : ∃ j, Bindery.listed Bindery.catalogues j ∧ ninetyEighthEntry ≤ (j+1)*(j+1) := by
  obtain ⟨n,u⟩ := Bindery.cutoff Bindery.catalogues
  induction n with
  | zero =>
    have a : ninetyEighthEntry ≤ 0*0 := Bindery.upper u
    have b := ninetyEighthLarge
    omega
  | succ n ih =>
    by_cases a : Bindery.listed Bindery.catalogues n
    · exact ⟨n,a,Bindery.upper u⟩
    apply ih
    intro i h
    have e := u i h
    have k : i ≠ n := by rintro rfl;exact a h
    omega

def area (j : Nat) := (j+1)*(j+1)

theorem horizon {f : Nat → Nat} (u : Spectrum.binary (fun i j => i ≤ f (area j))) :
    ∃ m, ninetyEighthEntry ≤ m ∧ f m < supply schedule := by
  obtain ⟨j,⟨c,w,⟨k,a⟩,e⟩,b⟩ := highFile
  obtain ⟨q,d⟩ := Distances.finiteRange (fun z => f (area z)) k
  let lamp : Beacon := fun i => ¬ ∃ z, i ≤ f (area z) ∧ c z
  have bright : lamp q := by
    rintro ⟨z,r,g⟩
    exact absurd r (Nat.not_le_of_lt (d z (a z g)))
  have h := (firstFlash bright).1
  have cold : f (area j) < delay lamp :=
    Nat.lt_of_not_ge fun y => h ⟨j,y,e⟩
  exact ⟨area j,b,Nat.lt_of_lt_of_le cold (available (broadcast u w))⟩
end
end Tickets

/- SubstitutionDepth -/
namespace Substitution
open Classical
noncomputable section
open Strata (Update)
open Spectrum (Map)

abbrev Shift := Update → Update

def recur (W : Shift → Shift) (V : Shift) : Nat → Shift
  | 0 => V
  | n+1 => W (recur W V n)

def cross (W : Shift → Shift) (V : Shift) (U : Update) (T : Map) (p : Nat → Nat) (x : Nat) :=
  recur W V (p x) U T p x

def stepUp := cross (cross Strata.ring) Spectrum.chorus
  (Spectrum.chorus Cadence.sweep) Cadence.flight

def liftAt (p : Nat → Nat) (x : Nat) := p (stepUp (Octave.height p) x + 2)

def passage (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ liftAt p ((j+1)*(j+1))

def limit := liftAt Kinetic.pulse

theorem answer (i j) : (∃ Y, passage Y i j) ↔ i ≤ limit (Tickets.area j) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Substitution

/- HarmonicsSubstitution -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.su_recur {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires Clock (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))))) e (fun _ _ => @Substitution.recur) 420 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h8 := h5.map (h4.map (Form.num.map h4))
    let h9 := e.with h8
    let h10 := h9.with h5
    let h11 := h10.with h4
    let h14 := ((h8.here e).under h5).under h4
    let h16 := (h5.here h9).under h4
    let h18 := h4.here h10
    let h25 := h11.with Form.num
    let h27 := h16.under Form.num
    let h30 := ((h14.under Form.num).ap h27).ap (h18.under Form.num)
    let h31 := Form.num.here h11
    let h39 := h5.every (h4.every (Form.num.every ((h30.ap (h31.succ)).test (h27.ap (h30.ap h31)))))
    refine h8.solve ((h5.every (h4.every ((((h14.ap h16).ap h18).ap (Gate.nat 0 h11)).test h18))).and h39) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Substitution.recur.eq_2,b,← h]
    rintro rfl
    exact ⟨Substitution.recur.eq_1,Substitution.recur.eq_2⟩
  decide

theorem Gate.su_cross {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) (wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) e (fun _ _ => @Substitution.cross) 1450 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := h4.map h4
    let h6 := e.with h5
    let h7 := h6.with h4
    let h8 := h7.with h3
    let h9 := h8.with h2
    let h10 := h9.with h1
    let h18 := (((((h5.here e).under h4).under h3).under h2).under h1).under Form.num
    let h24 := ((((h4.here h6).under h3).under h2).under h1).under Form.num
    let h27 := (h1.here h9).under Form.num
    let h28 := Form.num.here h10
    let h34 := (((h3.here h7).under h2).under h1).under Form.num
    let h38 := ((h2.here h8).under h1).under Form.num
    let h40 := ((((((Gate.su_recur (h10.with Form.num)).ap h18).ap h24).ap (h27.ap h28)).ap h34).ap h38).ap h27
    let h45 := h3.abstract h3 (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num (h40.ap h28))))
    exact (h5.abstract h5 (h4.abstract h4 h45))
  decide

theorem Gate.su_stepUp {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Substitution.stepUp) 1730 := by
  apply Gate.grow
  · let h1 := Gate.su_cross e
    let h5 := Gate.sp_chorus e
    exact ((((h1.ap (h1.ap (Gate.st_ring e))).ap h5).ap (h5.ap (Gate.cad_sweep e))).ap (Gate.cad_flight e))
  decide

theorem Gate.su_liftAt {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Substitution.liftAt) 2010 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.su_stepUp h3).ap ((Gate.oc_height h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.su_passage {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Substitution.passage Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h21 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h24 := ((Gate.su_liftAt h4).ap h6).ap (((Gate.l_mul h4).ap h21).ap h21)
    let h25 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h24
    let h29 := Form.num.map Form.truth
    exact (Form.num.abstract h29 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h25))))
  decide
end
end Harmonics

/- SubstitutionGrowth -/
namespace Substitution
open Classical
noncomputable section
open Chime TreeColors Spectrum Strata

theorem encoded : Spectrum.binary (fun i j => i ≤ limit (Tickets.area j)) :=
  fromBox passage (Harmonics.Gate.su_passage Harmonics.desk Harmonics.Form.num) _ answer

theorem duration : ∃ m, ninetyEighthEntry ≤ m ∧ limit m < Tickets.supply Tickets.schedule :=
  Tickets.horizon encoded

structure enlarges (W : Shift → Shift) : Prop where
  again : ∀ {V}, grows V → grows (W V)
  margin : ∀ {V U T p x}, grows V → pushes U → rising T → fast p → 256 ≤ x →
    2 * V U T p x < W V U T p x
variable {W : Shift → Shift} {V : Shift} {U : Update} {T : Map} {p : Rate} {n m x : Nat}

theorem enlarges.each (w : enlarges W) (g : grows V) (i : Nat) : grows (recur W V i) := by
  induction i with
  | zero => exact g
  | succ _ v => exact w.again v

theorem enlarges.order (w : enlarges W) (g : grows V) (l : pushes U) (u : rising T)
    (s : fast p) (h : 256 ≤ x) (r : n ≤ m) :
    recur W V n U T p x ≤ recur W V m U T p x := by
  induction r with
  | refl => exact Nat.le_refl _
  | @step k _ a =>
    have v := w.margin (w.each g k) l u s h
    rw [recur]
    omega

theorem enlarges.higher (w : enlarges W) (g : grows V) (l : pushes U) (u : rising T)
    (s : fast p) (h : 256 ≤ x) (r : n < p x) : 2 * recur W V n U T p x < cross W V U T p x :=
  Nat.lt_of_lt_of_le (w.margin (w.each g n) l u s h) (w.order g l u s h (n:=n+1) r)

theorem enlarges.next (w : enlarges W) : enlarges (cross W) where
  again g := {
    again := fun l => {
      rise := fun u p s x h => ((w.each g (p x)).again l).rise u p s x h
      carry := fun u v p q s t a x y h b => Nat.le_trans
        (((w.each g (p x)).again l).carry u v p q s t a x y h b)
        (w.order g l u t (Nat.le_trans h b) (a _ _ h b))
      margin := fun u s h => ((w.each g _).again l).margin u s h
    }
    margin := fun l u s h => (w.each g _).margin l u s h
  }
  margin g l u s h := w.higher g l u s h (n:=0) (by have := s _ h; omega)

theorem ground : enlarges Strata.ring where
  again g := g.next
  margin g l u s h := g.dominates l u s h (n:=1) (by have := s _ h;omega)

theorem swift : rising stepUp :=
  ((ground.next.next.again Strata.base).again diagonal.more).rise Cadence.takesOff

theorem ascends : lifts stepUp :=
  ((ground.next.next.again Strata.base).again diagonal.more).carry Cadence.takesOff Cadence.carries

theorem measure : Spectrum.pays (stepUp (ArrowRows.step (Summit.count Summit.rank98))) limit :=
  Octave.measure.raise ascends swift
end
end Substitution

/- SubstitutionVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false

theorem ninetyNinthContinuations (n) :
    Tickets.representatives (Tickets.readable n) ([n]::Tickets.choices n) :=
  Tickets.enumeration n

theorem ninetyNinthExact (n) : Tickets.memory n = 2^n+1 := Tickets.exactStates n

theorem ninetyNinthEncoding (s : Tickets.Address) : Tickets.write (Tickets.read s) = s :=
  Tickets.writeRead s

theorem ninetyNinthCards : Tickets.cards.length = 109 := Tickets.cardsSize

theorem ninetyNinthNetwork {n e} (h : e ∈ Bindery.nest Bindery.seed n) :
    Tickets.measured e (3*n) := Tickets.translation h

theorem ninetyNinthTime :
    ∃ m, ninetyEighthEntry ≤ m ∧ Substitution.limit m < Tickets.supply Tickets.schedule :=
  Substitution.duration

theorem ninetyNinthReader :
    ninetyNinthEntry = 2^Tickets.supply Tickets.schedule + 1 := Tickets.exactStates _
attribute [local irreducible] Tickets.schedule Tickets.supply ninetyNinthEntry
namespace Summit

def rank99 := Substitution.stepUp (step (count rank98))

theorem duration99 {x} (w : fits x ninetyEighthEntry) :
    2^(step (count rank99) x) + 2 ≤ Tickets.supply Tickets.schedule := by
  obtain ⟨m,h,g⟩ := ninetyNinthTime
  exact Nat.le_trans (Nat.succ_le_succ
    (Substitution.measure ⟨w.1,Nat.le_trans w.2 h⟩)) g

theorem liftStates {a d k : Nat} (h : a = 2^k+1) (v : d ≤ k) : 2^d < a := by
  rw [h]
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) v)

theorem state99 {x} (w : fits x ninetyEighthEntry) :
    2^(2^(step (count rank99) x)+2) < ninetyNinthEntry :=
  liftStates ninetyNinthReader (duration99 w)

theorem measured99 {x} (w : fits x ninetyEighthEntry) :
    2^(step (count rank99) x) < ninetyNinthEntry :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) Nat.lt_two_pow_self) (state99 w)

theorem transfer99 {x} (w : fits x ninetyEighthEntry) :
    fits (step (count rank99) x) ninetyNinthEntry ∧
    step (count rank99) x < ninetyNinthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured99 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank99 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem ninetyNinthJump :
    repeatOp unit (Summit.count Summit.rank99 ninetyEighthEntry) ninetyEighthEntry < ninetyNinthEntry :=
  (Summit.transfer99 ⟨ninetyEighthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyNinthWins : ninetyEighthEntry < ninetyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyEighthLarge))
    (Fresh.single ninetyEighthLarge PlotScale.ninetyNinthJump)

theorem ninetyNinthLarge : 256 ≤ ninetyNinthEntry :=
  Nat.le_trans ninetyEighthLarge (Nat.le_of_lt ninetyNinthWins)
end
end TreeColors
