import Transversals


/- DistancesGraph -/
namespace Distances
open Classical
noncomputable section

abbrev Pattern := Nat → Nat → Prop

def rare (p : Pattern) (d : Nat) := ∃ k, ∀ e, p d e → e < k

def proper (p : Pattern) (k : Nat) (c : Nat → Nat) :=
  (∀ i, c i < k) ∧ ∀ i d, 0 < d → rare p d → c i ≠ c (i+d)

def chromatic (p : Pattern) :=
  if h : ∃ k, (∃ c, proper p k c) ∧ ∀ j c, proper p j c → k ≤ j then choose h else 0
end
end Distances

/- DistancesSheet -/
namespace Distances
open Classical
noncomputable section
universe u

abbrev Field.{l} := (A : Type l) × A

abbrev bundle {A : Type u} (x : A) : Field.{u} := ⟨A,x⟩

structure Sample.{l} where
  α : Type l
  β : Type l
  v : Field.{l}
  w : Field.{l}
  fn : v.1 → w.1
  seq : List v.1

def plain (A B : Type u) (v w : Field.{u}) : Sample.{u} :=
  ⟨A,B,v,w,fun _ => w.2,[]⟩

def neutral.{l} : Sample.{l} :=
  plain (ULift.{l} Nat) (ULift.{l} Nat)
    (bundle (ULift.up.{l} 0)) (bundle (ULift.up.{l} 0))

structure Row where
  index : Nat
  a : Sample.{0}
  b : Sample.{1}
  c : Sample.{2}
  d : Sample.{3}

def origin (n : Nat) : Row := ⟨n,neutral,neutral,neutral,neutral⟩

abbrev Ink := Nat × Field.{4}

abbrev Column := Row → Ink

def ink0 (v : Field.{0}) : Ink := (0,bundle (bundle (bundle (bundle v))))

def ink1 (v : Field.{1}) : Ink := (1,bundle (bundle (bundle v)))

def ink2 (v : Field.{2}) : Ink := (2,bundle (bundle v))

def ink3 (v : Field.{3}) : Ink := (3,bundle v)

def ink4 (v : Field.{4}) : Ink := (4,v)

def specimens (s : Row → Sample.{u}) (ink : Field.{u} → Ink) : List Column :=
  [fun r => ink (s r).v, fun r => ink (s r).w,
   fun r => ink (bundle (s r).fn), fun r => ink (bundle ((s r).fn (s r).v.2)),
   fun r => ink (bundle ((s r).v.2,(s r).w.2)),
   fun r => ink (bundle (s r).seq), fun r => ink (bundle ((s r).v.2 :: (s r).seq)),
   fun r => ink (bundle ([] : List (s r).α))]

def spaces (s : Row → Sample.{u}) (ink : Field.{u+1} → Ink) : List Column :=
  [fun r => ink (bundle (s r).α), fun r => ink (bundle (s r).β),
   fun r => ink (bundle (s r).v.1), fun r => ink (bundle (s r).w.1),
   fun r => ink (bundle ((s r).α × (s r).β)), fun r => ink (bundle ((s r).α → (s r).β)),
   fun r => ink (bundle (List (s r).α)), fun r => ink (bundle (s r).v)]

def promoted.{i,j} (s : Row → Sample.{i}) (ink : Field.{max i j} → Ink)
    (above : Field.{(max i j)+1} → Ink) : List Column :=
  [fun r => ink (bundle (ULift.up.{j} (s r).v.2)),
   fun r => above (bundle (ULift.{j} (s r).α))]

def standards : List Column :=
  [fun r => ink0 (bundle r.index), fun r => ink0 (bundle r.index.succ),
   fun _ => ink0 (bundle 0), fun _ => ink0 (bundle True),
   fun _ => ink0 (bundle true), fun _ => ink0 (bundle ()),
   fun _ => ink1 (bundle Nat), fun _ => ink1 (bundle Prop),
   fun _ => ink1 (bundle Bool), fun _ => ink1 (bundle Unit),
   fun _ => ink2 (bundle Type), fun _ => ink2 (bundle Field.{0}),
   fun _ => ink3 (bundle (Type 1)), fun _ => ink3 (bundle Field.{1}),
   fun _ => ink4 (bundle (Type 2)), fun _ => ink4 (bundle Field.{2})]

def columns :=
  standards ++
  specimens Row.a ink0 ++ specimens Row.b ink1 ++ specimens Row.c ink2 ++ specimens Row.d ink3 ++
  spaces Row.a ink1 ++ spaces Row.b ink2 ++ spaces Row.c ink3 ++ spaces Row.d ink4 ++
  promoted.{0,1} Row.a ink1 ink2 ++ promoted.{0,2} Row.a ink2 ink3 ++
  promoted.{0,3} Row.a ink3 ink4 ++ promoted.{1,2} Row.b ink2 ink3 ++
  promoted.{1,3} Row.b ink3 ink4 ++ promoted.{2,3} Row.c ink3 ink4
end
end Distances

/- DistancesPattern -/
namespace Distances
open Classical
noncomputable section

abbrev Table := Nat → Row

abbrev Position := Nat × Column

abbrev Pair := Position × Position

def extend (a : Table) (r : Row) : Table
  | 0 => r
  | i+1 => a i

def legal (m : Nat) (p : Position) := p.1 < m ∧ p.2 ∈ columns

def read (a : Table) (p : Position) := p.2 (a p.1)

def matrix (m : Nat) (a : Table) (p : Pair) :=
  legal m p.1 ∧ legal m p.2 ∧ read a p.1 = read a p.2

def Print : Nat → Type 5
  | 0 => Pair → Prop
  | h+1 => Print h → Prop

def impression (m : Nat) (a : Table) : (h : Nat) → Print h
  | 0 => matrix m a
  | h+1 => fun t => ∃ r, impression (m+1) (extend a r) h = t

def layers := (List.range columns.length).foldl (fun x i => x*(i+1)) 1

def pattern : Pattern :=
  fun i j => impression 1 (fun _ => origin i) layers = impression 1 (fun _ => origin j) layers

def palette := chromatic pattern
end
end Distances

/- ColorDistances -/
namespace TreeColors

noncomputable def ninetySixthEntry := Distances.palette
end TreeColors

/- DistancesFinite -/
namespace Distances
open Classical
noncomputable section
universe u

def parts {α : Type u} : List α → List (List α)
  | [] => [[]]
  | x::l => parts l ++ (parts l).map (x::·)

def masks {α : Type u} (s : List α) : List (α → Prop) :=
  (parts s).map fun u x => x ∈ u

theorem keep {α : Type u} (p : α → Prop) (l : List α) :
    l.filter (fun x => decide (p x)) ∈ parts l := by
  induction l with
  | nil => simp [parts]
  | cons h t ih =>
    rw [parts,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact List.mem_append_left _ ih

theorem masked {α : Type u} (p : α → Prop) (s : List α)
    (a : ∀ x, p x → x ∈ s) : p ∈ masks s := by
  refine List.mem_map.mpr ⟨_,keep p s,?_⟩
  funext x
  apply propext
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨a x h,h⟩⟩

theorem many (m h) :
    ∃ l : List (Print h), ∀ a, impression m a h ∈ l := by
  induction h generalizing m with
  | zero =>
    let cells := (List.range m).flatMap fun i => columns.map fun c => (i,c)
    have avail (p) (u : legal m p) : p ∈ cells :=
      List.mem_flatMap.mpr ⟨_,List.mem_range.mpr u.1,List.mem_map.mpr ⟨_,u.2,rfl⟩⟩
    let pairs := cells.flatMap fun p => cells.map fun q => (p,q)
    refine ⟨masks pairs,fun a => masked (matrix m a) pairs ?_⟩
    exact fun p u => List.mem_flatMap.mpr
      ⟨_,avail _ u.1,List.mem_map.mpr ⟨_,avail _ u.2.1,rfl⟩⟩
  | succ h ih =>
    obtain ⟨l,b⟩ := ih (m+1)
    refine ⟨masks l,fun a => masked (fun t => ∃ r, impression (m+1) (extend a r) h = t) l ?_⟩
    rintro _ ⟨_,rfl⟩
    exact b _

theorem uniform {α : Type u} (f : Nat → α) (l : List α) :
    ∃ k, ∀ i, f i ∈ l → (∃ b, ∀ j, f j = f i → j < b) → i < k := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨k,u⟩ := ih
    by_cases h : ∃ b, ∀ j, f j = a → j < b
    · obtain ⟨b,d⟩ := h
      refine ⟨max k b,fun i w r => ?_⟩
      rcases List.mem_cons.mp w with t|t
      · have := d i t
        omega
      have := u i t r
      omega
    refine ⟨k,fun i w r => ?_⟩
    rcases List.mem_cons.mp w with t|t
    · rw [t] at r
      exact absurd r h
    exact u i t r

theorem cut : ∃ k, ∀ i, rare pattern i → i < k := by
  obtain ⟨l,s⟩ := many 1 layers
  obtain ⟨k,t⟩ := uniform (fun i => impression 1 (fun _ => origin i) layers) l
  exact ⟨k,fun i h => t i (s _) (by
    obtain ⟨b,v⟩ := h
    exact ⟨b,fun j r => v j r.symm⟩)⟩
end
end Distances

/- DistancesColor -/
namespace Distances
open Classical
noncomputable section

theorem wheel {k} (u : 0 < k) (r : ∀ d, rare pattern d → d < k) :
    proper pattern k (fun i => i%k) := by
  refine ⟨fun i => Nat.mod_lt i u,?_⟩
  intro i d v s h
  have w := r d s
  have m := Nat.mod_add_div i k
  have n := Nat.mod_add_div (i+d) k
  change i%k = (i+d)%k at h
  have z : i/k < (i+d)/k := by
    apply Nat.lt_of_not_ge
    intro a
    have := Nat.mul_le_mul_left k a
    omega
  have t := Nat.mul_le_mul_left k z
  rw [Nat.mul_succ] at t
  omega

theorem optimum :
    (∃ c, proper pattern palette c) ∧ ∀ j c, proper pattern j c → palette ≤ j := by
  obtain ⟨k,h⟩ := cut
  have u : ∃ n c, proper pattern n c :=
    ⟨k+1,_,wheel (Nat.succ_pos _) (fun d v => Nat.lt_succ_of_lt (h d v))⟩
  have best : ∃ n, (∃ c, proper pattern n c) ∧ ∀ j c, proper pattern j c → n ≤ j := by
    obtain ⟨n,a⟩ := u
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases p : ∃ j, j < n ∧ ∃ c, proper pattern j c
      · obtain ⟨j,t,v⟩ := p
        exact ih j t v
      exact ⟨n,a,fun j c h => Nat.le_of_not_gt (fun v => p ⟨j,v,c,h⟩)⟩
  rw [palette,chromatic,dite_eq_left best]
  exact choose_spec best

theorem span {d : Nat} (u : ∀ i, 0 < i → i ≤ d → rare pattern i) : d < palette := by
  obtain ⟨c,h,v⟩ := optimum.1
  have sep (i j : Nat) (b : j ≤ d) (a : i < j) : c i ≠ c j := by
    have m := v i (j-i) (by omega) (u _ (by omega) (by omega))
    rw [show i+(j-i) = j from by omega] at m
    exact m
  have dis : ((List.range (d+1)).map c).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ q r
    exact sep i j (Nat.le_of_lt_succ (List.mem_range.mp q)) r
  have sub : (List.range (d+1)).map c ⊆ List.range palette := by
    intro j v
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp v
    exact List.mem_range.mpr (h i)
  have m := dis.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at m
  exact m
end
end Distances

/- DistancesLink -/
namespace Distances
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u
variable {m h : Nat} {a b : Table} {x y z w : Card}

def pigment : Card → Ink
  | .low p => ink0 p
  | .mid p => ink1 p
  | .high p => ink2 p
  | .top p => ink3 p
  | .sky A => ink4 (bundle A)

theorem packed {A : Type u} {x y : A} (d : bundle x = bundle y) : x = y :=
  eq_of_heq (Sigma.mk.inj d).2

theorem unmixed {x y} (u : pigment x = pigment y) : x = y := by
  cases x <;> cases y <;> have k := congrArg Prod.fst u <;>
    simp only [pigment,ink0,ink1,ink2,ink3,ink4] at k <;> try contradiction
  · exact congrArg _ (packed (packed (packed (packed (Prod.mk.inj u).2))))
  · exact congrArg _ (packed (packed (packed (Prod.mk.inj u).2)))
  · exact congrArg _ (packed (packed (Prod.mk.inj u).2))
  · exact congrArg _ (packed (Prod.mk.inj u).2)
  exact congrArg _ (packed (Prod.mk.inj u).2)

def marked (f : Row → Card) := (fun r => pigment (f r)) ∈ columns

def twin (m h : Nat) (a b : Table) := impression m a h = impression m b h

theorem twin.rev (u : twin m h a b) : twin m h b a := Eq.symm u

theorem twin.more (u : twin m (h+1) a b) (r : Row) :
    ∃ s, twin (m+1) h (extend a r) (extend b s) := by
  have v := congrFun (show (fun t => ∃ z, impression (m+1) (extend a z) h = t) =
    (fun t => ∃ z, impression (m+1) (extend b z) h = t) from u)
    (impression (m+1) (extend a r) h)
  have l := (Iff.of_eq v).mp ⟨r,rfl⟩
  obtain ⟨s,t⟩ := l
  exact ⟨s,t.symm⟩

def shared (m : Nat) (a b : Table) (x y : Card) :=
  ∃ i, i < m ∧ ∃ f, marked f ∧ f (a i) = x ∧ f (b i) = y

theorem shared.rev (t : shared m a b x y) : shared m b a y x := by
  obtain ⟨i,z,f,p,c,d⟩ := t
  exact ⟨i,z,f,p,d,c⟩

theorem shared.more (t : shared m a b x y) {r s} : shared (m+1) (extend a r) (extend b s) x y := by
  obtain ⟨i,z,f,p,c,d⟩ := t
  exact ⟨i+1,Nat.succ_lt_succ z,f,p,c,d⟩

theorem shared.new {f} (u : marked f) {r s} :
    shared (m+1) (extend a r) (extend b s) (f r) (f s) :=
  ⟨0,Nat.succ_pos _,f,u,rfl,rfl⟩

theorem twin.agree (t : twin m h a b) (u : shared m a b x y)
    (v : shared m a b x z) : y = z := by
  induction h generalizing m a b with
  | zero =>
    obtain ⟨i,e,g,r,rfl,rfl⟩ := u
    obtain ⟨j,d,f,q,l,rfl⟩ := v
    let p : Pair := ((i,fun a => pigment (g a)),(j,fun a => pigment (f a)))
    have h : matrix m a p := ⟨⟨e,r⟩,⟨d,q⟩,congrArg pigment l.symm⟩
    rw [show matrix m a = matrix m b from t] at h
    exact unmixed h.2.2
  | succ h ih =>
    obtain ⟨s,l⟩ := t.more (origin 0)
    exact ih l u.more v.more
end
end Distances

/- DistancesCapture -/
namespace Distances
open Classical
noncomputable section
open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

def captured (p : Check) :=
  ∀ ⦃m h a b x y z x' y' z'⦄, twin m (h+1) a b → shared m a b x x' →
    shared m a b y y' → shared m a b z z' → p x y z → p x' y' z'

theorem captured.both (k : captured p) (w : twin m (h+1) a b)
    (l : shared m a b x x') (r : shared m a b y y') (d : shared m a b z z') :
    p x y z ↔ p x' y' z' := ⟨k w l r d,k w.rev l.rev r.rev d.rev⟩

theorem graph {f g u} (t : marked f) (s : marked g) (v : marked u)
    (e : ∀ x y z, p x y z ↔ ∃ r, x = f r ∧ y = g r ∧ z = u r) : captured p := by
  intro m h a b x y z x' y' z' q l r d w
  obtain ⟨i,rfl,rfl,rfl⟩ := (e x y z).mp w
  obtain ⟨j,k⟩ := q.more i
  exact (e _ _ _).mpr ⟨j,k.agree l.more (shared.new t),k.agree r.more (shared.new s),
    k.agree d.more (shared.new v)⟩

theorem edge {f g} (t : marked f) (s : marked g)
    (e : ∀ x y z, p x y z ↔ ∃ r, x = f r ∧ y = g r) : captured p := by
  intro m h a b x y z x' y' z' q l r d w
  obtain ⟨i,rfl,rfl⟩ := (e x y z).mp w
  obtain ⟨j,k⟩ := q.more i
  exact (e _ _ _).mpr ⟨j,k.agree l.more (shared.new t),k.agree r.more (shared.new s)⟩

theorem fixed {v} (t : marked (fun _ => v)) : captured (Rooks.fixedCard v) := by
  intro m h a b x y z x' y' z' q l r d w
  obtain ⟨j,k⟩ := q.more (origin 0)
  rw [show x = v from w] at l
  exact k.agree l.more (shared.new t)

theorem standard {f} (u : (fun r => pigment (f r)) ∈ standards) : marked f := by
  unfold marked
  simp only [columns,List.mem_append,u,true_or]

theorem natural : marked (fun r => Rooks.small.dot r.index) := by
  apply standard
  change (fun r : Row => ink0 (bundle r.index)) ∈ _
  simp [standards]

theorem core {p} (u : p ∈ Rooks.pieces) : captured p := by
  simp [Rooks.pieces] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro m h a b x y z x' y' z' q l r d w
    rw [show x = y from w] at l
    exact q.agree l r
  · refine edge natural (g:=fun i => Rooks.small.dot (i.index+1)) ?_ ?_
    · apply standard
      change (fun r : Row => ink0 (bundle r.index.succ)) ∈ _
      simp [standards]
    intro x y z
    exact ⟨fun ⟨n,a,b⟩ => ⟨origin n,a,b⟩,fun ⟨r,a,b⟩ => ⟨r.index,a,b⟩⟩
  all_goals
    refine fixed ?_
    apply standard
    simp [standards,pigment,Rooks.Size.dot,Rooks.small,bundle]
end
end Distances

/- DistancesLayer -/
namespace Distances
open Classical
noncomputable section
open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

/-- Each row has one independent sample at each level. -/
structure Shelf (s : Size.{u}) where
  get : Row → Sample.{u}
  covers : ∀ t, ∃ i, get i = t
  vi : Field.{u} → Ink
  ti : Field.{u+1} → Ink
  value : ∀ t, pigment (s.showAt t) = vi t
  type : ∀ A, pigment (s.name A) = ti (bundle A)
  left : ∀ ⦃f⦄, f ∈ specimens get vi → f ∈ columns
  right : ∀ ⦃f⦄, f ∈ spaces get ti → f ∈ columns

def floor0 : Shelf Rooks.small where
  get := Row.a
  covers := fun t => ⟨{ origin 0 with a := t },rfl⟩
  vi := ink0
  ti := ink1
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]

def floor1 : Shelf Rooks.middle where
  get := Row.b
  covers := fun t => ⟨{ origin 0 with b := t },rfl⟩
  vi := ink1
  ti := ink2
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]

def floor2 : Shelf Rooks.large where
  get := Row.c
  covers := fun t => ⟨{ origin 0 with c := t },rfl⟩
  vi := ink2
  ti := ink3
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]

def floor3 : Shelf Rooks.upper where
  get := Row.d
  covers := fun t => ⟨{ origin 0 with d := t },rfl⟩
  vi := ink3
  ti := ink4
  value := fun _ => rfl
  type := fun _ => rfl
  left := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
  right := by
    intro f h
    simp only [columns,List.mem_append,h,true_or,or_true]
variable {s : Size.{u}}

theorem Shelf.display (d : Shelf s) {f : Sample.{u} → Field.{u}}
    (h : (fun i => d.vi (f (d.get i))) ∈ specimens d.get d.vi) :
    marked (fun i => s.showAt (f (d.get i))) := by
  unfold marked
  simp only [d.value]
  exact d.left h

theorem Shelf.title (d : Shelf s) {f : Sample.{u} → Type u}
    (h : (fun i => d.ti (bundle (f (d.get i)))) ∈ spaces d.get d.ti) :
    marked (fun i => s.name (f (d.get i))) := by
  unfold marked
  simp only [d.type]
  exact d.right h

def element (v : Field.{u}) : Sample.{u} := plain v.1 v.1 v v

def spacesOf (A B : Type u) : Sample.{u} := { neutral with α := A, β := B }

theorem Shelf.visible (d : Shelf s) : marked (fun i => s.showAt (d.get i).v) :=
  d.display (f:=Sample.v) (by simp [specimens])

theorem Shelf.named (d : Shelf s) : marked (fun i => s.name (d.get i).α) :=
  d.title (f:=Sample.α) (by simp [spaces])

theorem present (x : Card) : ∃ i f, marked f ∧ f i = x := by
  cases x with
  | low v =>
    obtain ⟨i,b⟩ := floor0.covers (element v)
    exact ⟨i,_,floor0.visible,by rw [b]; rfl⟩
  | mid v =>
    obtain ⟨i,b⟩ := floor1.covers (element v)
    exact ⟨i,_,floor1.visible,by rw [b]; rfl⟩
  | high v =>
    obtain ⟨i,b⟩ := floor2.covers (element v)
    exact ⟨i,_,floor2.visible,by rw [b]; rfl⟩
  | top v =>
    obtain ⟨i,b⟩ := floor3.covers (element v)
    exact ⟨i,_,floor3.visible,by rw [b]; rfl⟩
  | sky A =>
    obtain ⟨i,b⟩ := floor3.covers (spacesOf A A)
    exact ⟨i,_,floor3.named,by rw [b]; rfl⟩
end
end Distances

/- DistancesImages -/
namespace Distances
open Classical
noncomputable section
open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}
variable {s : Size.{u}}

theorem Shelf.images (d : Shelf s) {p} (b : p ∈ Rooks.tests s) : captured p := by
  have f := d.visible
  have g := d.named
  have z := d.display (f:=Sample.w) (by simp [specimens])
  have q := d.title (f:=Sample.β) (by simp [spaces])
  simp [Rooks.tests] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine edge f (d.title (f:=fun c => c.v.1) (by simp [spaces])) ?_
    intro x y _
    constructor
    · rintro ⟨v,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (element v)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,l,h⟩ => ⟨(d.get i).v,l,h⟩
  · refine graph g q (d.title (f:=fun c => c.α × c.β) (by simp [spaces])) ?_
    intro x y w
    constructor
    · rintro ⟨A,B,rfl,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A B)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).α,(d.get i).β,a,b,c⟩
  · refine graph f z (d.display (f:=fun c => bundle (c.v.2,c.w.2)) (by simp [specimens])) ?_
    intro x y w
    constructor
    · rintro ⟨v,a,rfl,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (plain v.1 a.1 v a)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).v,(d.get i).w,a,b,c⟩
  · refine graph g q (d.title (f:=fun c => c.α → c.β) (by simp [spaces])) ?_
    intro x y w
    constructor
    · rintro ⟨A,B,rfl,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A B)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).α,(d.get i).β,a,b,c⟩
  · refine graph (d.display (f:=fun c => bundle c.fn) (by simp [specimens])) f
      (d.display (f:=fun c => bundle (c.fn c.v.2)) (by simp [specimens])) ?_
    intro x y w
    constructor
    · rintro ⟨v,a,rfl,rfl,l,rfl,h⟩
      obtain ⟨i,t⟩ := d.covers ⟨v.1,a.1,v,a,l,[]⟩
      refine ⟨i,by rw [t],by rw [t],?_⟩
      rw [t]
      have ha : a = bundle (l v.2) := by rw [h]
      exact congrArg _ ha
    rintro ⟨i,c,d',e⟩
    exact ⟨(d.get i).v,bundle ((d.get i).fn (d.get i).v.2),d',e,(d.get i).fn,c,rfl⟩
  · refine edge g (d.title (f:=fun c => List c.α) (by simp [spaces])) ?_
    intro x y _
    constructor
    · rintro ⟨A,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A A)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b⟩ => ⟨(d.get i).α,a,b⟩
  · refine edge g (d.display (f:=fun c => bundle ([] : List c.α)) (by simp [specimens])) ?_
    intro x y _
    constructor
    · rintro ⟨A,rfl,rfl⟩
      obtain ⟨i,t⟩ := d.covers (spacesOf A A)
      exact ⟨i,by rw [t]; rfl,by rw [t]; rfl⟩
    exact fun ⟨i,a,b⟩ => ⟨(d.get i).α,a,b⟩
  refine graph f (d.display (f:=fun c => bundle c.seq) (by simp [specimens]))
    (d.display (f:=fun c => bundle (c.v.2 :: c.seq)) (by simp [specimens])) ?_
  intro x y w
  constructor
  · rintro ⟨a,rfl,l,rfl,rfl⟩
    obtain ⟨i,t⟩ := d.covers ⟨a.1,a.1,a,a,id,l⟩
    exact ⟨i,by rw [t],by rw [t],by rw [t]⟩
  exact fun ⟨i,a,b,c⟩ => ⟨(d.get i).v,a,(d.get i).seq,b,c⟩
end
end Distances

/- DistancesAcross -/
namespace Distances
open Classical
noncomputable section
open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

theorem upLevel {s : Size.{u}} {t : Size.{u+1}} (d : Shelf s) (a : Shelf t)
    (k : d.ti = a.vi)
    (l : (fun _ => pigment (t.name (Type u))) ∈ standards)
    (r : (fun _ => pigment (t.name Field.{u})) ∈ standards)
    (w : p ∈ Rooks.next s t) : captured p := by
  simp [Rooks.next] at w
  rcases w with rfl|rfl|rfl
  · have v : marked (fun i => t.dot (d.get i).v) := by
      unfold marked
      simp only [Rooks.Size.dot,a.value,← k]
      apply d.right
      simp [spaces,bundle]
    refine edge d.visible v ?_
    intro x y _
    constructor
    · rintro ⟨b,rfl,rfl⟩
      obtain ⟨i,z⟩ := d.covers (element b)
      exact ⟨i,by rw [z]; rfl,by rw [z]; rfl⟩
    exact fun ⟨i,a,b⟩ => ⟨(d.get i).v,a,b⟩
  · exact fixed (standard l)
  exact fixed (standard r)

theorem transport {s : Size.{u}} {t : Size.{max u v}} (d : Shelf s) (a : Shelf t)
    (k : ∀ ⦃f⦄, f ∈ promoted.{u,v} d.get a.vi a.ti → f ∈ columns)
    (w : p ∈ Rooks.lifts.{u,v} s t) : captured p := by
  simp [Rooks.lifts] at w
  rcases w with rfl|rfl
  · have v' : marked (fun i => t.name (ULift.{v} (d.get i).α)) := by
      unfold marked
      simp only [a.type]
      exact k (by simp [promoted])
    refine edge d.named v' ?_
    intro x y _
    constructor
    · rintro ⟨A,rfl,rfl⟩
      obtain ⟨i,z⟩ := d.covers (spacesOf A A)
      exact ⟨i,by rw [z]; rfl,by rw [z]; rfl⟩
    exact fun ⟨i,b,c⟩ => ⟨(d.get i).α,b,c⟩
  have v' : marked (fun i => t.dot (ULift.up.{v} (d.get i).v.2)) := by
    unfold marked
    simp only [Rooks.Size.dot,a.value]
    exact k (by simp [promoted])
  refine edge d.visible v' ?_
  intro x y _
  constructor
  · rintro ⟨v,rfl,rfl⟩
    obtain ⟨i,z⟩ := d.covers (element v)
    exact ⟨i,by rw [z]; rfl,by rw [z]; rfl⟩
  exact fun ⟨i,b,c⟩ => ⟨(d.get i).v,b,c⟩

theorem capturedAll (u : p ∈ Rooks.checks) : captured p := by
  simp only [Rooks.checks,List.mem_append] at u
  rcases u with u|h
  case inr =>
    refine transport.{2,3} floor2 floor3 ?_ h
    intro f t
    change f ∈ promoted.{2,3} Row.c ink3 ink4 at t
    simp only [columns,List.mem_append,t,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{1,3} floor1 floor3 ?_ h
    intro f t
    change f ∈ promoted.{1,3} Row.b ink3 ink4 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{1,2} floor1 floor2 ?_ h
    intro f t
    change f ∈ promoted.{1,2} Row.b ink2 ink3 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{0,3} floor0 floor3 ?_ h
    intro f t
    change f ∈ promoted.{0,3} Row.a ink3 ink4 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{0,2} floor0 floor2 ?_ h
    intro f t
    change f ∈ promoted.{0,2} Row.a ink2 ink3 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine transport.{0,1} floor0 floor1 ?_ h
    intro f t
    change f ∈ promoted.{0,1} Row.a ink1 ink2 at t
    simp only [columns,List.mem_append,t,true_or,or_true]
  rcases u with u|h
  case inr =>
    refine upLevel floor2 floor3 rfl ?_ ?_ h <;>
      simp [standards,Rooks.upper,pigment]
  rcases u with u|h
  case inr =>
    refine upLevel floor1 floor2 rfl ?_ ?_ h <;>
      simp [standards,Rooks.large,pigment]
  rcases u with u|h
  case inr =>
    refine upLevel floor0 floor1 rfl ?_ ?_ h <;>
      simp [standards,Rooks.middle,pigment]

  rcases u with (((k|k)|k)|k)|k
  · exact core k
  · exact floor0.images k
  · exact floor1.images k
  · exact floor2.images k
  exact floor3.images k
end
end Distances

/- DistancesPlay -/
namespace Distances
open Classical
noncomputable section
open Rooks (Card Size Check)
universe u v
variable {m h : Nat} {a b : Table} {x y z x' y' z' : Card} {p : Check}

def parallelAt (m : Nat) (a b : Table) (k : Nat) (s t : Rooks.Table) :=
  ∀ i, i < k → shared m a b (s i) (t i)
variable {k : Nat} {s t : Rooks.Table}

theorem parallelAt.rev (u : parallelAt m a b k s t) : parallelAt m b a k t s :=
  fun i j => (u i j).rev

theorem newHand (q : twin m (h+1) a b) (u : parallelAt m a b k s t) (c : Card) :
    ∃ d i j, twin (m+1) h (extend a i) (extend b j) ∧
      parallelAt (m+1) (extend a i) (extend b j) (k+1) (Rooks.push c s) (Rooks.push d t) := by
  obtain ⟨i,f,r,rfl⟩ := present c
  obtain ⟨j,w⟩ := q.more i
  refine ⟨f j,i,j,w,?_⟩
  intro p l
  cases p with
  | zero => exact shared.new r
  | succ p => exact (u p (Nat.lt_of_succ_lt_succ l)).more

theorem inspected {g} (z : g ∈ Rooks.openings k) (q : twin m (h+1) a b)
    (u : parallelAt m a b k s t) : Rooks.win g s ↔ Rooks.win g t := by
  simp only [Rooks.openings,List.mem_flatMap,List.mem_map,List.mem_range] at z
  obtain ⟨c,r,i,v,j,w,l,d,rfl⟩ := z
  exact (capturedAll r).both q (u _ v) (u _ w) (u _ d)

theorem allGames (n) {g} (z : g ∈ Rooks.stock k n) (v : n < h) (q : twin m h a b)
    (u : parallelAt m a b k s t) : Rooks.win g s ↔ Rooks.win g t := by
  induction n generalizing m h k a b s t g with
  | zero =>
    cases h with
    | zero => omega
    | succ h => exact inspected z q u
  | succ n ih =>
    rw [Rooks.stock] at z
    rcases List.mem_append.mp z with w|w
    · rcases List.mem_append.mp w with r|r
      · exact ih r (by omega) q u
      obtain ⟨i,e,l⟩ := List.mem_flatMap.mp r
      obtain ⟨j,d,rfl⟩ := List.mem_map.mp l
      rw [Rooks.win,Rooks.win,ih e (by omega) q u,ih d (by omega) q u]
    obtain ⟨f,r,rfl⟩ := List.mem_map.mp w
    cases h with
    | zero => omega
    | succ h =>
      constructor
      · rintro ⟨c,j⟩
        obtain ⟨d,_,_,e,b⟩ := newHand q u c
        exact ⟨d,fun g => j ((ih r (by omega) e b).mpr g)⟩
      rintro ⟨c,j⟩
      obtain ⟨d,_,_,e,b⟩ := newHand q.rev u.rev c
      exact ⟨d,fun g => j ((ih r (by omega) e b).mpr g)⟩
end
end Distances

/- SpectrumStages -/
namespace Spectrum
open Classical
noncomputable section

abbrev Map := (Nat → Nat) → Nat → Nat

def stages (U : Map → Map) (T : Map) : Nat → Map
  | 0 => T
  | n+1 => U (stages U T n)

def chorus (U : Map → Map) (T : Map) (p : Nat → Nat) (x : Nat) :=
  stages U T (p x) p x

def tide := chorus (chorus Cadence.sweep) Cadence.flight

def roof (p : Nat → Nat) (x : Nat) := p (tide (Cadence.heightAt p) x + 2)

def below (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ roof p (j+1)

def ceiling (x : Nat) := roof Kinetic.pulse x

theorem matchesCeiling (i j) : (∃ Y, below Y i j) ↔ i ≤ ceiling (j+1) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Spectrum

/- HarmonicsSpectrum -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.sp_stages {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires Clock (wires (wires Clock Clock) (wires Clock Clock)))))) e (fun _ _ => @Spectrum.stages) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h6 := h3.map (h2.map (Form.num.map h2))
    let h7 := e.with h6
    let h8 := h7.with h3
    let h9 := h8.with h2
    let h12 := ((h6.here e).under h3).under h2
    let h14 := (h3.here h7).under h2
    let h16 := h2.here h8
    let h23 := h9.with Form.num
    let h25 := h14.under Form.num
    let h28 := ((h12.under Form.num).ap h25).ap (h16.under Form.num)
    let h29 := Form.num.here h9
    let h37 := h3.every (h2.every (Form.num.every ((h28.ap (h29.succ)).test (h25.ap (h28.ap h29)))))
    refine h6.solve ((h3.every (h2.every ((((h12.ap h14).ap h16).ap (Gate.nat 0 h9)).test h16))).and h37) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Spectrum.stages.eq_2,b,← h]
    rintro rfl
    exact ⟨Spectrum.stages.eq_1,Spectrum.stages.eq_2⟩
  decide

theorem Gate.sp_chorus {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))) e (fun _ _ => @Spectrum.chorus) 830 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := e.with h3
    let h5 := h4.with h2
    let h6 := h5.with h1
    let h16 := ((h2.here h4).under h1).under Form.num
    let h17 := ((Gate.sp_stages (h6.with Form.num)).ap ((((h3.here e).under h2).under h1).under Form.num)).ap h16
    let h19 := (h1.here h5).under Form.num
    let h20 := Form.num.here h6
    let h27 := h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num (((h17.ap (h19.ap h20)).ap h19).ap h20)))
    exact (h3.abstract h3 h27)
  decide

theorem Gate.sp_tide {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Spectrum.tide) 930 := by
  apply Gate.grow
  · let h1 := Gate.sp_chorus e
    exact ((h1.ap (h1.ap (Gate.cad_sweep e))).ap (Gate.cad_flight e))
  decide

theorem Gate.sp_roof {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Spectrum.roof) 1030 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h13 := (Gate.l_add h3).ap (((Gate.sp_tide h3).ap ((Gate.cad_heightAt h3).ap h5)).ap (Form.num.here h2))
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap (h13.ap (Gate.nat 2 h3)))))
  decide

theorem Gate.sp_below {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Spectrum.below Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h21 := ((Gate.sp_roof h4).ap h6).ap (((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4))
    let h22 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h21
    let h26 := Form.num.map Form.truth
    exact (Form.num.abstract h26 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h22))))
  decide
end
end Harmonics

/- SpectrumTests -/
namespace Spectrum
open Classical
noncomputable section
open Rooks
open Harmonics (Jack)
open Harmonics.Jack

def binary (p : Nat → Nat → Prop) :=
  ∃ g ∈ stock 2 rounds, ∀ i j, win g (start i j) ↔ p i j

def relay (P : Type 2 → Nat → Nat → Prop) : Harmonics.Box :=
  ⟨time,.map time (.map time flag),fun Y _ i j => ULift.up (P Y i.down j.down)⟩

theorem fromBox (P : Type 2 → Nat → Nat → Prop) (h : relay P ∈ Harmonics.rack 3100)
    (p : Nat → Nat → Prop) (w : ∀ i j, (∃ Y, P Y i j) ↔ p i j) : binary p := by
  let a := fun _ : Offer => Type 2
  let e := opening.over a
  have l := opening.overOld a
  have c := (allBoxes 3100 _ h).go.atValue (Y:=fun y : Sigma a => y.2)
    (fun _ => ULift.up 0) (opening.point a) (highZero e)
  have t := label.map inUpper (highNat e) (highProp e)
  have s := item.apply inUpper c (item.pull initialLeft l) t
  have z := item.apply inUpper s (item.pull initialRight l) (highProp e)
  have b := truth z
  have v := query.some (P:=fun (w : Offer) (Y : Type 2) => P Y w.down.1 w.down.2) (baseSpace2 opening) b
  obtain ⟨g,d,b⟩ := v.showNow.later (r:=rounds) (by decide)
  exact ⟨g,d,fun i j => (b (ULift.up (i,j))).trans (w i j)⟩

theorem orderGame : binary Nat.le := by
  apply fromBox (fun _ => Nat.le)
  · exact (Harmonics.Gate.l_le Harmonics.desk Harmonics.Form.num).grow (m:=3100) (by decide)
  intro i j
  exact ⟨fun h => h.choose_spec,fun h => ⟨PUnit,h⟩⟩

theorem ceilingGame : binary (fun i j => i ≤ ceiling (j+1)) :=
  fromBox below (Harmonics.Gate.sp_below Harmonics.desk Harmonics.Form.num) _ matchesCeiling
end
end Spectrum

/- DistancesNumbers -/
namespace Distances
open Classical
noncomputable section
variable {m h : Nat} {a b : Table} {i j u v : Nat}

abbrev relates (m : Nat) (a b : Table) (i j : Nat) :=
  shared m a b (Rooks.small.dot i) (Rooks.small.dot j)

theorem numbered (t : twin m (h+1) a b) (i : Nat) :
    ∃ j s, twin (m+1) h (extend a (origin i)) (extend b s) ∧
      relates (m+1) (extend a (origin i)) (extend b s) i j := by
  obtain ⟨s,d⟩ := t.more (origin i)
  exact ⟨s.index,s,d,shared.new natural⟩

theorem aligned (t : twin m h a b) (r : relates m a b i j) (s : relates m a b i v) :
    j = v := Rooks.inSmall.one (t.agree r s)

theorem preserved {p} (l : Spectrum.binary p) (t : twin m h a b)
    (z : Rooks.rounds < h) (r : relates m a b i j) (s : relates m a b u v) :
    p i u ↔ p j v := by
  obtain ⟨g,f,c⟩ := l
  rw [← c,← c]
  apply allGames Rooks.rounds f z t
  intro k d
  match k with
  | 0 => exact r
  | _+1 => exact s

theorem prices {g} (t : g ∈ Rooks.challenges) : Spectrum.binary g := by
  obtain ⟨w,b,rfl⟩ := List.mem_map.mp t
  exact ⟨w,b,fun i j => Iff.rfl⟩

theorem retains {g} (l : Spectrum.binary g)
    (t : twin m (h+2) a b) (z : Rooks.rounds < h)
    (r : relates m a b i j) (s : relates m a b u v) :
    Rooks.frontier g i u → Rooks.frontier g j v := by
  rintro ⟨w,d⟩
  refine ⟨(preserved l t (by omega) r s).mp w,?_⟩
  intro x y p q a'
  obtain ⟨x',_,f,c⟩ := numbered t.rev x
  obtain ⟨y',_,k,e⟩ := numbered f y
  have b₁ := (preserved Spectrum.orderGame k z c.more r.rev.more.more).mp p
  have b₂ := (preserved Spectrum.orderGame k z e s.rev.more.more).mp q
  have b₃ := (preserved l k z c.more e).mp a'
  obtain ⟨rfl,rfl⟩ := d x' y' b₁ b₂ b₃
  exact ⟨aligned k.rev c.rev.more r.more.more,aligned k.rev e.rev s.more.more⟩

theorem atSite {i j} (v : pattern i j) (l : Rooks.rounds+4 < layers)
    {g} (u : g ∈ Rooks.challenges) {x y} (w : Rooks.frontier g x y)
    (s : i ≤ Spectrum.ceiling (x+1)) :
    ∃ a b, Rooks.frontier g a b ∧ j ≤ Spectrum.ceiling (a+1) := by
  have f : ∀ n, Rooks.rounds+4 < n →
      twin 1 n (fun _ => origin i) (fun _ => origin j) →
      ∃ a b, Rooks.frontier g a b ∧ j ≤ Spectrum.ceiling (a+1) := by
    intro n e t
    obtain ⟨h,rfl⟩ : ∃ h, n = h+4 := ⟨n-4,by omega⟩
    obtain ⟨a,_,p,r⟩ := numbered t x
    obtain ⟨b,_,q,d⟩ := numbered p y
    have c : relates 1 (fun _ => origin i) (fun _ => origin j) i j :=
      ⟨0,by decide,_,natural,rfl,rfl⟩
    exact ⟨a,b,retains (prices u) q (by omega) r.more d w,
      (preserved Spectrum.ceilingGame q (by omega) c.more.more r.more).mp s⟩
  exact f _ l v
end
end Distances

/- DistancesClique -/
namespace Distances
open Classical
noncomputable section
set_option maxRecDepth 4096

theorem width : columns.length = 92 := by decide

theorem enough : Rooks.rounds+4 < layers := by decide

theorem finiteRange (f : Nat → Nat) (k : Nat) : ∃ n, ∀ j, j < k → f j < n := by
  induction k with
  | zero => exact ⟨0,fun _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨n,d⟩ := ih
    refine ⟨n+f k+1,fun j h => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|t
    · omega
    have := d j t
    omega

theorem forced {x y} (p : Rooks.board Rooks.challenges x y)
    (i) (d : i ≤ Spectrum.ceiling (x+1)) : rare pattern i := by
  obtain ⟨g,q,h⟩ := p
  obtain ⟨k,r⟩ := Rooks.boundedRows g
  obtain ⟨n,e⟩ := finiteRange (fun j => Spectrum.ceiling (j+1)) k
  refine ⟨n,fun j w => ?_⟩
  obtain ⟨a,b,v,t⟩ := atSite w enough q h d
  exact Nat.lt_of_le_of_lt t (e a (r a b v))

theorem highSquare :
    ∃ x y, Rooks.auction ≤ x+1 ∧ Rooks.board Rooks.challenges x y := by
  have hi := TreeColors.ninetyFifthLarge
  change 256 ≤ Rooks.auction at hi
  obtain ⟨r,c,u,v,w⟩ := TreeColors.ninetyFifthMaximum.1
  change Rooks.separate Rooks.auction r at u
  by_cases h : ∃ i, i < Rooks.auction ∧ Rooks.auction ≤ r i+1
  · obtain ⟨i,t,l⟩ := h
    exact ⟨_,_,l,w i t⟩
  have d : ((List.range Rooks.auction).map r).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
        fun i j p e => p (u _ _ (List.mem_range.mp i) (List.mem_range.mp j) e)))
  have sub : (List.range Rooks.auction).map r ⊆ List.range (Rooks.auction-1) := by
    intro j g
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp g
    have z := Nat.lt_of_not_ge (fun u => h ⟨i,List.mem_range.mp t,u⟩)
    exact List.mem_range.mpr (by omega)
  have l := d.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at l
  omega

theorem cost :
    ∃ n, Rooks.auction ≤ n ∧ Spectrum.ceiling n < palette := by
  obtain ⟨x,y,d,w⟩ := highSquare
  exact ⟨x+1,d,span fun i _ t => forced w i t⟩
end
end Distances

/- SpectrumGain -/
namespace Spectrum
open Classical
noncomputable section
open Chime TreeColors

/-- Accelerate a whole transformation while preserving comparisons. -/
structure pushes (U : Map → Map) : Prop where
  rise : ∀ {T}, rising T → rising (U T)
  carry : ∀ {T}, rising T → lifts T → lifts (U T)
  margin : ∀ {T p x}, rising T → fast p → 256 ≤ x → 2*T p x < U T p x
variable {T : Map} {U : Map → Map} {p q : Rate} {x y n m : Nat}

theorem pushes.up (l : pushes U) (u : rising T) (i) : rising (stages U T i) := by
  induction i with
  | zero => exact u
  | succ _ ih => exact l.rise ih

theorem pushes.travels (l : pushes U) (u : rising T) (v : lifts T) (i) :
    lifts (stages U T i) := by
  induction i with
  | zero => exact v
  | succ j ih => exact l.carry (l.up u j) ih

theorem pushes.steady (l : pushes U) (u : rising T) (s : fast p)
    (h : 256 ≤ x) (d : n ≤ m) : stages U T n p x ≤ stages U T m p x := by
  induction d with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have a := l.margin (l.up u j) s h
    rw [stages]
    omega

theorem pushes.gain (l : pushes U) (u : rising T) (s : fast p)
    (h : 256 ≤ x) (d : n < p x) :
    2 * stages U T n p x < chorus U T p x :=
  Nat.lt_of_lt_of_le (l.margin (l.up u n) s h) (l.steady u s h (n:=n+1) d)

theorem pushes.more (l : pushes U) : pushes (chorus U) where
  rise u p s x h := l.up u (p x) p s x h
  carry u v p q s t a x y h g := Nat.le_trans
    (l.travels u v (p x) p q s t a x y h g) (l.steady u t (Nat.le_trans h g) (a _ _ h g))
  margin u s h := l.gain u s h (n:=0) (by have := s _ h; omega)

theorem diagonal : pushes Cadence.sweep where
  rise := fun h => Cadence.rises h
  carry := fun h => Cadence.obeys h
  margin := by
    intro T p x u s h
    have a : T p x ≤ advance T p x x := u.monotone s h (show 1 ≤ x by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a) (Cadence.overtakes u s h)

theorem veryFast : rising tide := diagonal.more.more.rise Cadence.takesOff

theorem respects : lifts tide := diagonal.more.more.carry Cadence.takesOff Cadence.carries
end
end Spectrum

/- SpectrumMeasure -/
namespace Spectrum
open Classical
noncomputable section
open TreeColors Chime TreeColors.ArrowRows TreeColors.Summit
attribute [local irreducible] Summit.count rank94 rank95 ArrowRows.step repeatOp
  PlotScale.unit Kinetic.pulse Kinetic.heat Kinetic.capacitor

/-- The input y need only dominate x. This form makes the estimate
independent of the choice of a site on an earlier frontier. -/
def pays (a f : Rate) :=
  ∀ ⦃x y⦄, fits x y → 2^(step (Summit.count a) x) < f y
variable {f a : Rate} {T : Map}

theorem pays.speed (u : pays a f) : fast f := by
  intro x h
  have t := Nat.lt_trans Nat.lt_two_pow_self (u (x:=x) ⟨h,Nat.le_refl _⟩)
  exact Nat.lt_trans (rowDoubles a h) t

theorem pays.covers (u : pays a f) : under (step (Summit.count a)) f :=
  fun _ _ h g => Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self (u ⟨h,g⟩))

theorem pays.raise (u : pays a f) (l : lifts T) (v : rising T) :
    pays (T (step (Summit.count a))) (fun y => Kinetic.pulse (T f y + 2)) := by
  intro x y w
  have hi := l _ _ (rowSpeed a) u.speed u.covers _ _ w.1 w.2
  have sz := v.preserves (rowSpeed a) x w.1
  have b := Nat.le_trans hi (ticks _)
  have h := w.1
  have d := report (by omega) b (Nat.le_trans (show x ≤ _ from Nat.le_trans
    (Nat.le_mul_of_pos_left x (by decide : 0 < 2)) (Nat.le_of_lt sz)) b)
  unfold step at d ⊢
  rw [Summit.count]
  exact d

theorem earlier : pays rank95 (Cadence.heightAt Kinetic.pulse) := by
  intro x y w
  rw [rank95]
  exact Cadence.newAt w

theorem measured : pays (tide (step (Summit.count rank95))) ceiling :=
  earlier.raise respects veryFast
end
end Spectrum

/- SpectrumVictory -/
namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetySixthPalette : (∃ c, Distances.proper Distances.pattern ninetySixthEntry c) ∧
    ∀ j c, Distances.proper Distances.pattern j c → ninetySixthEntry ≤ j := Distances.optimum

theorem ninetySixthWidth : Distances.columns.length = 92 := Distances.width

theorem ninetySixthFinite :
    ∃ k, ∀ d, Distances.rare Distances.pattern d → d < k := Distances.cut

theorem ninetySixthInterval {d}
    (u : ∀ i, 0 < i → i ≤ d → Distances.rare Distances.pattern i) :
    d < ninetySixthEntry := Distances.span u

theorem ninetySixthChecks {p} (h : p ∈ Rooks.checks) :
    Distances.captured p := Distances.capturedAll h

theorem ninetySixthForced {x y} (p : Rooks.board Rooks.challenges x y)
    (i) (d : i ≤ Spectrum.ceiling (x+1)) : Distances.rare Distances.pattern i :=
  Distances.forced p i d

theorem ninetySixthSize :
    ∃ n, ninetyFifthEntry ≤ n ∧ Spectrum.ceiling n < ninetySixthEntry := Distances.cost
namespace Summit

def rank96 := Spectrum.tide (step (count rank95))

theorem measured96 {x} (w : fits x ninetyFifthEntry) :
    2^(step (count rank96) x) < ninetySixthEntry := by
  obtain ⟨n,u,v⟩ := ninetySixthSize
  exact Nat.lt_trans (Spectrum.measured ⟨w.1,Nat.le_trans w.2 u⟩) v

theorem transfer96 {x} (w : fits x ninetyFifthEntry) :
    fits (step (count rank96) x) ninetySixthEntry ∧
    step (count rank96) x < ninetySixthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured96 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank96 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem ninetySixthJump :
    repeatOp unit (Summit.count Summit.rank96 ninetyFifthEntry) ninetyFifthEntry < ninetySixthEntry :=
  (Summit.transfer96 ⟨ninetyFifthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetySixthWins : ninetyFifthEntry < ninetySixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetyFifthLarge))
    (Fresh.single ninetyFifthLarge PlotScale.ninetySixthJump)

theorem ninetySixthLarge : 256 ≤ ninetySixthEntry :=
  Nat.le_trans ninetyFifthLarge (Nat.le_of_lt ninetySixthWins)
end
end TreeColors

/- LocksExchange -/
namespace Locks
open Classical
noncomputable section

abbrev Gate := Nat → Nat → Prop

abbrev Motion := Nat → Nat

def localTo (g : Gate) (k : Nat) := ∀ i j, g i j → i < k ∧ j < k

def allowed (l : List Gate) (i j : Nat) := ∃ g ∈ l, (∃ k, localTo g k) ∧ g i j

def exchange (i j x : Nat) := if x = i then j else if x = j then i else x

inductive reachable (l : List Gate) : Motion → Prop where
  | initial : reachable l id
  | move {f i j} : reachable l f → allowed l i j → reachable l (fun x => exchange i j (f x))

def exactList (l : List Gate) (a : List Motion) :=
  a.Nodup ∧ ∀ f, f ∈ a ↔ reachable l f

def order (l : List Gate) :=
  if h : ∃ a, exactList l a then (choose h).length else 0
end
end Locks

/- LocksObjects -/
namespace Locks
open Classical
noncomputable section
universe u v

abbrev Val.{l} := (A : Type l) × A

inductive Object where
  | literal (level : Nat) (value : Val.{4})
  | pair (l r : Object)

abbrev Rel := Object → Object → Prop

abbrev put {A : Type u} (x : A) : Val.{u} := ⟨A,x⟩

def ground (v : Val.{0}) : Object := .literal 0 (put (ULift.up.{4} v))

def first (v : Val.{1}) : Object := .literal 1 (put (ULift.up.{4} v))

def second (v : Val.{2}) : Object := .literal 2 (put (ULift.up.{4} v))

def third (v : Val.{3}) : Object := .literal 3 (put (ULift.up.{4} v))

def fourth (v : Type 3) : Object := .literal 4 (put v)

def natural (i : Nat) := ground (put i)

def arc {A : Type u} (l r : A → Object) : Rel :=
  fun x y => ∃ i, x = l i ∧ y = r i

def both {A : Type u} {B : Type v} (l : A → Object) (r : B → Object)
    (f : A → B → Object) : Rel :=
  fun x y => ∃ i j, x = .pair (l i) (r j) ∧ y = f i j

def rules (data : Val.{u} → Object) (kind : Type u → Object) : List Rel :=
  [arc data (fun x => kind x.1),
   arc data (fun x => data (put (fun _ : x.1 => x.2))),
   arc kind (fun A => kind (List A)),
   arc kind (fun A => data (put ([] : List A))),
   both kind kind (fun A B => kind (A × B)),
   both kind kind (fun A B => kind (A → B)),
   both data data (fun x y => data (put (x.2,y.2))),
   fun x y => ∃ (v : Val.{u}) (l : List v.1),
     x = .pair (data v) (data (put l)) ∧ y = data (put (v.2::l)),
   fun x y => ∃ (v : Val.{u}) (A : Type u) (f : v.1 → A),
     x = .pair (data (put f)) (.pair (data v) (kind A)) ∧ y = data (put (f v.2))]

def shift.{i,j} (lo : Val.{i} → Object) (name : Type i → Object)
    (hi : Val.{max i j} → Object) (title : Type (max i j) → Object) :=
  [arc lo (fun x => hi (put (ULift.up.{j} x.2))),
   arc name (fun A => title (ULift.{j} A))]

def left : Rel := fun x y => ∃ z, x = .pair y z

def right : Rel := fun x y => ∃ z, x = .pair z y

def successor := arc natural (fun i => natural (i+1))

def weak : Rel := fun x y => ∃ i j, x = natural i ∧ y = natural j ∧ i ≤ j

def fixed (v : Object) : Rel := fun _ y => y = v

def base :=
  [Eq,left,right,successor,weak] ++
  [natural 0,ground (put True),ground (put true),ground (put ()),
   first (put Nat),first (put Prop),first (put Bool),first (put Unit),
   second (put Type),second (put Val.{0}),third (put (Type 1)),third (put Val.{1}),
   fourth (Type 2),fourth Val.{2}].map fixed ++
  [arc ground (fun v => first (put v)),arc first (fun v => second (put v)),
   arc second (fun v => third (put v)),arc third (fun v => .literal 4 (put v))]

def operations := base ++
  rules ground (fun A => first (put A)) ++ rules first (fun A => second (put A)) ++
  rules second (fun A => third (put A)) ++ rules third fourth ++
  shift.{0,0} ground (fun A => first (put A)) ground (fun A => first (put A)) ++
  shift.{1,1} first (fun A => second (put A)) first (fun A => second (put A)) ++
  shift.{2,2} second (fun A => third (put A)) second (fun A => third (put A)) ++
  shift.{3,3} third fourth third fourth ++
  shift.{0,1} ground (fun A => first (put A)) first (fun A => second (put A)) ++
  shift.{0,2} ground (fun A => first (put A)) second (fun A => third (put A)) ++
  shift.{0,3} ground (fun A => first (put A)) third fourth ++
  shift.{1,2} first (fun A => second (put A)) second (fun A => third (put A)) ++
  shift.{1,3} first (fun A => second (put A)) third fourth ++
  shift.{2,3} second (fun A => third (put A)) third fourth
end
end Locks

/- LocksAlgebra -/
namespace Locks
open Classical
noncomputable section

def backwards (r : Rel) : Rel := fun x y => r y x

def outside (r : Rel) : Rel := fun x y => ¬ r x y

def meet (r s : Rel) : Rel := fun x y => r x y ∧ s x y

def through (r s : Rel) : Rel := fun x y => ∃ z, r x z ∧ s z y

def build : Nat → List Rel
  | 0 => operations
  | n+1 =>
    let b := build n
    b ++ b.map backwards ++ b.map outside ++
      b.flatMap (fun r => b.flatMap fun s => [meet r s,through r s])

/-- One round per possible two-letter transition table on the primitive relations. -/
def budget := operations.length ^ (2 * operations.length)

def authorizations : List Gate :=
  (build budget).map fun r i j => r (natural i) (natural j)

def total := order authorizations
end
end Locks

/- ColorLocks -/
namespace TreeColors

noncomputable def ninetySeventhEntry := Locks.total
end TreeColors

/- LocksPermutations -/
namespace Locks
open Classical
noncomputable section

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def swap (i j : Nat) (f : Motion) : Motion := fun x => exchange i j (f x)

def arrangements : Nat → List Motion
  | 0 => [id]
  | n+1 => (List.range (n+1)).flatMap fun j => (arrangements n).map (swap n j)

def acts (n : Nat) (f : Motion) :=
  (∀ i j, f i = f j → i = j) ∧ ∀ i, n ≤ i → f i = i
variable {n : Nat} {f : Motion}

theorem restore (i j x : Nat) : exchange i j (exchange i j x) = x := by
  by_cases u : x = i
  · subst x
    by_cases d : j = i <;> simp [exchange,d]
  by_cases v : x = j
  · subst x
    simp [exchange,u]
  simp [exchange,u,v]

theorem undo (i j : Nat) (f) : swap i j (swap i j f) = f := funext fun _ => restore _ _ _

theorem acts.weaken (a : acts n f) : acts (n+1) f :=
  ⟨a.1,fun i h => a.2 i (by omega)⟩

theorem acts.swap {i j} (a : acts n f) (u : i < n) (v : j < n) : acts n (Locks.swap i j f) := by
  constructor
  · intro x y e
    exact a.1 _ _ ((restore i j (f x)).symm.trans
      ((congrArg (exchange i j) e).trans (restore i j (f y))))
  intro k h
  simp [Locks.swap,a.2 k h,exchange,show k ≠ i from by omega,show k ≠ j from by omega]

theorem acts.bound (a : acts n f) (i) (d : i < n) : f i < n := by
  apply Nat.lt_of_not_ge
  intro h
  have := a.1 (f i) i (a.2 _ h)
  omega

theorem all (n : Nat) (f : Motion) : f ∈ arrangements n ↔ acts n f := by
  induction n generalizing f with
  | zero =>
    rw [arrangements,List.mem_singleton]
    exact ⟨fun h => by rw [h]; exact ⟨fun _ _ d => d,fun _ _ => rfl⟩,
      fun t => funext fun i => t.2 i (Nat.zero_le _)⟩
  | succ n ih =>
    rw [arrangements]
    constructor
    · intro u
      obtain ⟨i,h,w⟩ := List.mem_flatMap.mp u
      obtain ⟨p,v,rfl⟩ := List.mem_map.mp w
      exact ((ih p).mp v).weaken.swap (Nat.lt_succ_self _) (List.mem_range.mp h)
    intro h
    have b := h.bound n (Nat.lt_succ_self _)
    have d : acts n (swap n (f n) f) := by
      have g := h.swap (Nat.lt_succ_self _) b
      refine ⟨g.1,fun i u => ?_⟩
      rcases Nat.eq_or_lt_of_le u with rfl|l
      · by_cases w : f n = n <;> simp [swap,exchange,w]
      exact g.2 i l
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr b,List.mem_map.mpr
      ⟨_,(ih _).mpr d,undo _ _ _⟩⟩

theorem last {n} (i) (h : f ∈ arrangements n) : swap n i f n = i := by
  have g := (all _ _).mp h
  simp [swap,g.2 n (Nat.le_refl _),exchange]

theorem noRepeat (n) : (arrangements n).Nodup := by
  induction n with
  | zero => simp [arrangements]
  | succ n ih =>
    rw [arrangements,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      apply (List.nodup_iff_pairwise_ne.mp ih).imp
      intro f g e d
      exact e ((undo n i f).symm.trans ((congrArg (swap n i) d).trans (undo n i g)))
    apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
    intro i j d f h g u e
    obtain ⟨a,c,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,q,rfl⟩ := List.mem_map.mp u
    exact d ((last i c).symm.trans ((congrFun e n).trans (last j q)))

theorem many (n) : (arrangements n).length = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (l : List Nat) :
        (l.flatMap fun i => (arrangements n).map (swap n i)).length =
          l.length * factorial n := by
      induction l with
      | nil => simp
      | cons i l d => simp [List.flatMap_cons,ih,d,Nat.succ_mul,Nat.add_comm]
    rw [arrangements,h,List.length_range,factorial]
end
end Locks

/- LocksBound -/
namespace Locks
open Classical
noncomputable section
variable {l : List Gate} {n : Nat} {f : Motion}

def limits (l : List Gate) (n : Nat) := ∀ i j, allowed l i j → i < n ∧ j < n

theorem limited (l : List Gate) : ∃ n, limits l n := by
  induction l with
  | nil => exact ⟨0,by simp [limits,allowed]⟩
  | cons g l ih =>
    obtain ⟨k,d⟩ := ih
    by_cases h : ∃ j, localTo g j
    · obtain ⟨m,u⟩ := h
      refine ⟨max m k,?_⟩
      rintro i j ⟨p,v,w,a⟩
      rcases List.mem_cons.mp v with rfl|z
      · have := u i j a
        omega
      have := d i j ⟨_,z,w,a⟩
      omega
    refine ⟨k,?_⟩
    rintro i j ⟨p,v,w,a⟩
    rcases List.mem_cons.mp v with rfl|z
    · exact absurd w h
    exact d i j ⟨_,z,w,a⟩

theorem confined (u : limits l n) (v : reachable l f) : acts n f := by
  induction v with
  | initial => exact ⟨fun _ _ e => e,fun _ _ => rfl⟩
  | move _ w ih => exact ih.swap (u _ _ w).1 (u _ _ w).2

theorem enumeration (l) : ∃ a, exactList l a ∧ order l = a.length := by
  obtain ⟨n,d⟩ := limited l
  have h : ∃ a, exactList l a := by
    refine ⟨(arrangements n).filter fun f => decide (reachable l f),
      (noRepeat n).sublist List.filter_sublist,?_⟩
    intro f
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun v => ⟨(all _ _).mpr (confined d v),v⟩⟩
  rw [order,dite_eq_left h]
  exact ⟨_,choose_spec h,rfl⟩

theorem upper (d : limits l n) : order l ≤ factorial n := by
  obtain ⟨a,u,e⟩ := enumeration l
  rw [e,← many]
  exact u.1.length_le_of_subset fun _ m => (all _ _).mpr (confined d ((u.2 _).mp m))

def complete (l : List Gate) (n : Nat) := ∀ i j, i < n → j < n → allowed l i j

theorem realize (u : complete l n) (v : f ∈ arrangements n) : reachable l f := by
  induction n generalizing f with
  | zero =>
    rw [arrangements,List.mem_singleton] at v
    rw [v]
    exact .initial
  | succ n ih =>
    obtain ⟨j,r,t⟩ := List.mem_flatMap.mp v
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp t
    have b : complete l n := fun i j a b => u i j (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b)
    exact .move (ih b k) (u _ _ (Nat.lt_succ_self _) (List.mem_range.mp r))

theorem lower (d : complete l n) : factorial n ≤ order l := by
  obtain ⟨a,u,e⟩ := enumeration l
  rw [e,← many]
  exact (noRepeat n).length_le_of_subset fun _ m => (u.2 _).mpr (realize d m)

theorem exactOrder (u : complete l n) (v : limits l n) : order l = factorial n :=
  Nat.le_antisymm (upper v) (lower u)

theorem enough {n} (h : 1 ≤ n) : n ≤ factorial n := by
  cases n with
  | zero => omega
  | succ n =>
    have pos (k) : 0 < factorial k := by
      induction k with
      | zero => exact Nat.zero_lt_succ _
      | succ k t => exact Nat.mul_pos (Nat.zero_lt_succ _) t
    exact Nat.le_mul_of_pos_right _ (pos n)
end
end Locks

/- LocksCore -/
namespace Locks
open Classical
noncomputable section
variable {m n : Nat} {r s : Rel}

def made (r : Rel) (n : Nat) := r ∈ build n

theorem made.raise (h : made r n) (w : n ≤ m) : made r m := by
  induction w with
  | refl => exact h
  | step _ ih =>
    unfold made at *
    rw [build]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ih))

theorem made.rev (h : made r n) : made (backwards r) (n+1) := by
  unfold made
  rw [build]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)))

theorem made.neg (h : made r n) : made (outside r) (n+1) := by
  unfold made
  rw [build]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))

theorem made.inter (h : made r n) (k : made s m) : made (meet r s) (max n m+1) := by
  unfold made
  rw [build]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h.raise (Nat.le_max_left _ _),
    List.mem_flatMap.mpr ⟨_,k.raise (Nat.le_max_right _ _),List.mem_cons_self⟩⟩)

theorem made.seq (h : made r n) (k : made s m) : made (through r s) (max n m+1) := by
  unfold made
  rw [build]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h.raise (Nat.le_max_left _ _),
    List.mem_flatMap.mpr ⟨_,k.raise (Nat.le_max_right _ _),by simp⟩⟩)

theorem baseRule (h : r ∈ base) : made r 0 := by
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or]

theorem eqRule : made Eq 0 := baseRule (by simp [base])

theorem leftRule : made left 0 := baseRule (by simp [base])

theorem rightRule : made right 0 := baseRule (by simp [base])

def anyEdge : Rel := fun _ _ => True

theorem anyRule : made anyEdge 3 := by
  have h := (eqRule.inter eqRule.neg).neg
  have t : outside (meet Eq (outside Eq)) = anyEdge := by
    funext x y
    simp [outside,meet,anyEdge]
  rw [t] at h
  exact h

theorem budgetSize : operations.length = 79 := by decide
end
end Locks

/- LocksCompute -/
namespace Locks
open Classical
noncomputable section
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

def computes (e x : I → Object) (n : Nat) :=
  ∃ r, made r n ∧ ∀ i b, r (e i) b ↔ b = x i

def answers (e : I → Object) (p : I → Prop) (n : Nat) :=
  ∃ r, made r n ∧ ∀ i b, r (e i) b ↔ p i

theorem computes.raise (t : computes e x n) (v : n ≤ m) : computes e x m := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t.raise v,u⟩

theorem answers.raise (t : answers e p n) (v : n ≤ m) : answers e p m := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t.raise v,u⟩

theorem answers.change (t : answers e p n) (v : ∀ i, p i ↔ q i) : answers e q n := by
  rw [← funext fun i => propext (v i)]
  exact t

theorem computes.pull (t : computes e x n) (a : J → I) :
    computes (fun j => e (a j)) (fun j => x (a j)) n := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t,fun j => u _⟩

theorem answers.pull (t : answers e p n) (a : J → I) :
    answers (fun j => e (a j)) (fun j => p (a j)) n := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t,fun j => u _⟩

theorem computes.self (e : I → Object) : computes e e 0 :=
  ⟨_,eqRule,fun _ _ => eq_comm⟩

theorem computes.step {r : Rel} (t : computes e x n)
    (u : made r m) (v : ∀ i b, r (x i) b ↔ b = y i) :
    computes e y (max n m + 1) := by
  obtain ⟨s,w,h⟩ := t
  refine ⟨_,w.seq u,?_⟩
  intro i b
  simp only [through,h,exists_eq_left,v]

theorem computes.bind (u : computes e x n) (t : computes x y m) :
    computes e y (max n m+1) := by
  obtain ⟨_,r,s⟩ := t
  exact u.step r s

theorem computes.branch (u : computes e x n) (t : answers x p m) :
    answers e p (max n m+1) := by
  obtain ⟨s,w,h⟩ := u
  obtain ⟨r,a,b⟩ := t
  refine ⟨_,w.seq a,?_⟩
  intro i j
  simp only [through,h,exists_eq_left,b]

theorem computes.join (u : computes e x n) (t : computes e y m) :
    computes e (fun i => Object.pair (x i) (y i)) (max n m+3) := by
  obtain ⟨r,w,h⟩ := u
  obtain ⟨s,a,b⟩ := t
  refine ⟨_,((w.seq leftRule.rev).inter (a.seq rightRule.rev)).raise (by omega),?_⟩
  intro i j
  simp only [meet,through,h,b,exists_eq_left,backwards,left,right]
  cases j <;> simp

theorem pairLeft (x y : I → Object) :
    computes (fun i => Object.pair (x i) (y i)) x 0 :=
  ⟨_,leftRule,fun i j => by simp [left,eq_comm]⟩

theorem pairRight (x y : I → Object) :
    computes (fun i => Object.pair (x i) (y i)) y 0 :=
  ⟨_,rightRule,fun i j => by simp [right,eq_comm]⟩

theorem computes.left (u : computes e (fun i => Object.pair (x i) (y i)) n) :
    computes e x (n+1) := by simpa using u.bind (pairLeft x y)

theorem computes.right (u : computes e (fun i => Object.pair (x i) (y i)) n) :
    computes e y (n+1) := by simpa using u.bind (pairRight x y)
end
end Locks

/- LocksAnswers -/
namespace Locks
open Classical
noncomputable section
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

theorem answers.not (u : answers e p n) : answers e (fun i => ¬ p i) (n+1) := by
  obtain ⟨r,t,w⟩ := u
  exact ⟨_,t.neg,fun i b => not_congr (w i b)⟩

theorem answers.and (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i ∧ q i) (max n m+1) := by
  obtain ⟨r,t,w⟩ := u
  obtain ⟨s,z,h⟩ := v
  exact ⟨_,t.inter z,fun i b => and_congr (w i b) (h i b)⟩

theorem answers.imp (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i → q i) (max n m+3) :=
  ((u.and v.not).not.raise (by omega)).change fun _ => by simp

theorem answers.or (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i ∨ q i) (max n m+3) :=
  ((u.not.and v.not).not.raise (by omega)).change fun i => by by_cases a : p i <;> simp [a]

theorem answers.iff (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i ↔ q i) (max n m+4) :=
  (((u.imp v).and (v.imp u)).raise (by omega)).change fun _ =>
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem answers.true (e : I → Object) : answers e (fun _ => True) 3 :=
  ⟨_,anyRule,fun _ _ => Iff.rfl⟩

theorem computes.test {r} (v : made r k) (u : computes e x n) (t : computes e y m) :
    answers e (fun i => r (x i) (y i)) (max n (max m k)+6) := by
  obtain ⟨f,a,b⟩ := u
  obtain ⟨g,c,d⟩ := t
  refine ⟨_,(((a.seq v).inter c).seq anyRule).raise (by omega),?_⟩
  intro i j
  simp only [through,anyEdge,and_true,meet,b,d,exists_eq_left,exists_eq_right]

theorem computes.same (u : computes e x n) (t : computes e y m) :
    answers e (fun i => x i = y i) (max n m+6) :=
  (computes.test eqRule u t).raise (by omega)

theorem computes.existsRight {r} (v : made r k) (u : computes e x n) :
    answers e (fun i => ∃ y, r (x i) y) (max n k+5) := by
  obtain ⟨f,a,b⟩ := u
  refine ⟨_,((a.seq v).seq anyRule).raise (by omega),?_⟩
  intro i j
  simp only [through,b,exists_eq_left,anyEdge,and_true]
end
end Locks

/- LocksBinder -/
namespace Locks
open Classical
noncomputable section
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

def domain {A : Type v} (f : A → Object) (n : Nat) :=
  answers id (fun x => ∃ a, x = f a) n

def attach {A : Type v} (e : I → Object) (f : A → Object) :=
  fun i : I × A => Object.pair (e i.1) (f i.2)

theorem computes.shift {A : Type v} (r : computes e x n) (f : A → Object) :
    computes (attach e f) (fun t => x t.1) (n+1) := by
  have a := r.pull (Prod.fst : I × A → I)
  exact ((pairLeft _ _).bind a).raise (by omega)

theorem current {A : Type v} (e : I → Object) (f : A → Object) :
    computes (attach e f) (fun t => f t.2) 0 := pairRight _ _

theorem domain.some {A : Type v} {f : A → Object} {P : I → A → Prop} (l : domain f n)
    (u : answers (attach e f) (fun i => P i.1 i.2) m) :
    answers e (fun i => ∃ x, P i x) (max n m+4) := by
  obtain ⟨r,v,w⟩ := (computes.branch (pairRight (fun x : Object × Object => x.1)
    (fun x => x.2)) (answers.pull l Prod.snd))
  obtain ⟨s,h,g⟩ := u
  refine ⟨_,(leftRule.rev.seq (v.inter h)).raise (by omega),?_⟩
  intro i j
  constructor
  · rintro ⟨t,⟨y,rfl⟩,a,b⟩
    obtain ⟨x,d⟩ := (w (e i,y) j).mp a
    change y = f x at d
    subst y
    exact ⟨x,(g (i,x) j).mp b⟩
  rintro ⟨x,d⟩
  exact ⟨_,⟨_,rfl⟩,(w (e i,f x) j).mpr ⟨x,rfl⟩,(g (i,x) j).mpr d⟩

theorem domain.every {A : Type v} {f : A → Object} {P : I → A → Prop} (l : domain f n)
    (u : answers (attach e f) (fun i => P i.1 i.2) m) :
    answers e (fun i => ∀ x, P i x) (max n m+6) :=
  (((domain.some (P:=fun i x => ¬ P i x) l u.not).not).raise (by omega)).change
    fun _ => by simp

theorem domain.where {A : Type v} {f : A → Object} (l : domain f n)
    {B : Type w} {g : B → Object} {good : A → Prop}
    (v : answers f good m) (u : ∀ x, (∃ y, x = g y) ↔ ∃ z, x = f z ∧ good z) :
    domain g (max n m + 1) := by
  obtain ⟨r,c,d⟩ := l
  obtain ⟨s,h,t⟩ := v
  refine ⟨_,c.inter h,fun i j => ?_⟩
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨y,e⟩ := (d i j).mp a
    subst i
    exact (u _).mpr ⟨y,rfl,(t y j).mp b⟩
  intro b
  obtain ⟨y,e,w⟩ := (u _).mp b
  subst i
  exact ⟨(d _ _).mpr ⟨_,rfl⟩,(t _ _).mpr w⟩
end
end Locks

/- LocksDomain -/
namespace Locks
open Classical
noncomputable section
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {A : Type v} {B : Type w} {f : A → Object} {g : B → Object}

theorem domain.fromArc {l : A → Object} (h : made (arc f l) n) : domain f (n+5) := by
  apply answers.raise
  · apply (computes.existsRight h (computes.self id)).change
    intro i
    exact ⟨fun ⟨_,v,r,_⟩ => ⟨v,r⟩,fun ⟨v,r⟩ => ⟨_,v,r,rfl⟩⟩
  omega

theorem domain.product (a : domain f n) (b : domain g m) :
    domain (fun p : A × B => Object.pair (f p.1) (g p.2)) (max n m+2) := by
  obtain ⟨r,u,d⟩ := a
  obtain ⟨s,v,t⟩ := b
  refine ⟨_,((leftRule.seq u).inter (rightRule.seq v)).raise (by omega),?_⟩
  intro i j
  constructor
  · rintro ⟨⟨y,⟨w,h⟩,m⟩,z,⟨k,l⟩,p⟩
    have r := Object.pair.inj (h.symm.trans l)
    obtain ⟨a,x⟩ := (d y j).mp m
    obtain ⟨b,u⟩ := (t z j).mp p
    exact ⟨(a,b),h.trans (congr (congrArg Object.pair x) (r.2.trans u))⟩
  rintro ⟨⟨a,b⟩,rfl⟩
  exact ⟨⟨_,⟨_,rfl⟩,(d _ _).mpr ⟨a,rfl⟩⟩,_,⟨_,rfl⟩,(t _ _).mpr ⟨b,rfl⟩⟩

theorem domain.equiv (a : domain f n) (u : ∀ y, (∃ z, y = f z) ↔ (∃ t, y = g t)) :
    domain g n := answers.change a u

def separates (f : A → Object) := ∀ ⦃i j⦄, f i = f j → i = j

theorem applyArc {a : I → A} {l} (s : separates f) (r : made (arc f l) 0)
    (u : computes e (fun i => f (a i)) n) : computes e (fun i => l (a i)) (n+1) := by
  apply computes.raise
  · apply computes.step u r
    intro i t
    constructor
    · rintro ⟨b,d,q⟩
      exact q.trans (congrArg l (s d).symm)
    exact fun q => ⟨a i,rfl,q⟩
  omega

theorem applyBoth {a : I → A} {b : I → B} {l} (s : separates f) (t : separates g)
    (r : made (both f g l) 0) (u : computes e (fun i => f (a i)) n)
    (v : computes e (fun i => g (b i)) m) :
    computes e (fun i => l (a i) (b i)) (max n m+4) := by
  apply computes.raise
  · apply computes.step (u.join v) r
    intro i w
    constructor
    · rintro ⟨c,d,h,q⟩
      have k := Object.pair.inj h
      have p := s k.1
      have r := t k.2
      subst c d
      exact q
    exact fun q => ⟨a i,b i,rfl,q⟩
  omega

theorem natDomain : domain natural 5 :=
  domain.fromArc (l:=fun i => natural (i+1)) (baseRule (by simp [base,successor]))

theorem pure {x} (h : fixed x ∈ base) (e : I → Object) : computes e (fun _ => x) 0 :=
  ⟨_,baseRule h,fun _ _ => Iff.rfl⟩
end
end Locks

/- LocksCode -/
namespace Locks
open Classical
noncomputable section
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
open Rooks (Card Check Size)

def key : Card → Object
  | .low t => ground t
  | .mid t => first t
  | .high t => second t
  | .top t => third t
  | .sky a => fourth a

theorem valEq {A : Type u} {x y : A} (h : put x = put y) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

theorem faithful : separates key := by
  intro a b e
  cases a <;> cases b <;>
    simp only [key,ground,first,second,third,fourth,Object.literal.injEq] at e <;>
    obtain ⟨h,d⟩ := e <;> try contradiction
  · exact congrArg _ (congrArg ULift.down (valEq d))
  · exact congrArg _ (congrArg ULift.down (valEq d))
  · exact congrArg _ (congrArg ULift.down (valEq d))
  · exact congrArg _ (congrArg ULift.down (valEq d))
  exact congrArg _ (valEq d)

theorem natFaithful : separates natural :=
  fun _ _ h => Rooks.inSmall.one (faithful (i:=Rooks.small.dot _) (j:=Rooks.small.dot _) h)

theorem le {a b : I → Nat} (r : computes e (fun i => natural (a i)) n)
    (s : computes e (fun i => natural (b i)) m) :
    answers e (fun i => a i ≤ b i) (max n m+6) := by
  apply answers.raise
  · apply (computes.test (baseRule (show weak ∈ _ from by simp [base])) r s).change
    intro i
    constructor
    · rintro ⟨x,y,a',b',h⟩
      rw [natFaithful a',natFaithful b']
      exact h
    exact fun t => ⟨_,_,rfl,rfl,t⟩
  omega

theorem succ {a : I → Nat} (r : computes e (fun i => natural (a i)) n) :
    computes e (fun i => natural (a i+1)) (n+1) :=
  applyArc natFaithful (l:=fun i => natural (i+1)) (baseRule (by simp [base,successor])) r

structure Zone (s : Size.{u}) : Prop where
  sound : Rooks.Sound s
  ops : ∀ ⦃r⦄, r ∈ rules (fun t => key (s.showAt t)) (fun A => key (s.name A)) → made r 0

theorem zone0 : Zone Rooks.small := by
  refine ⟨Rooks.inSmall,?_⟩
  intro r h
  change r ∈ rules ground (fun A => first (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem zone1 : Zone Rooks.middle := by
  refine ⟨Rooks.inMiddle,?_⟩
  intro r h
  change r ∈ rules first (fun A => second (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem zone2 : Zone Rooks.large := by
  refine ⟨Rooks.inLarge,?_⟩
  intro r h
  change r ∈ rules second (fun A => third (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem zone3 : Zone Rooks.upper := by
  refine ⟨Rooks.inUpper,?_⟩
  intro r h
  change r ∈ rules third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]
variable {s : Size.{u}}

theorem Zone.points (t : Zone s) : separates (fun v => key (s.showAt v)) :=
  fun _ _ d => t.sound.see (faithful d)

theorem Zone.tags (t : Zone s) : separates (fun A => key (s.name A)) :=
  fun _ _ d => t.sound.mark (faithful d)

theorem Zone.objects (t : Zone s) : domain (fun v => key (s.showAt v)) 5 :=
  domain.fromArc (l:=fun v => key (s.name v.1)) (t.ops (by simp [rules]))

theorem Zone.types (t : Zone s) : domain (fun v => key (s.name v)) 5 :=
  domain.fromArc (l:=fun v => key (s.name (List v))) (t.ops (by simp [rules]))
end
end Locks

/- LocksTests -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}

theorem cardDomain : domain key 17 := by
  have s := (((zone0.objects.or zone1.objects).or zone2.objects).or zone3.objects).or zone3.types
  apply (s.raise (by decide : _ ≤ 17)).change
  intro i
  constructor
  · rintro ((((⟨v,d⟩|⟨v,d⟩)|⟨v,d⟩)|⟨v,d⟩)|⟨v,d⟩)
    · exact ⟨.low v,d⟩
    · exact ⟨.mid v,d⟩
    · exact ⟨.high v,d⟩
    · exact ⟨.top v,d⟩
    exact ⟨.sky v,d⟩
  rintro ⟨x,rfl⟩
  cases x with
  | low v => exact .inl (.inl (.inl (.inl ⟨v,rfl⟩)))
  | mid v => exact .inl (.inl (.inl (.inr ⟨v,rfl⟩)))
  | high v => exact .inl (.inl (.inr ⟨v,rfl⟩))
  | top v => exact .inl (.inr ⟨v,rfl⟩)
  | sky v => exact .inr ⟨v,rfl⟩

def expresses (p : Check) :=
  ∀ ⦃I : Type 5⦄ ⦃e : I → Object⦄ ⦃n⦄ ⦃x y z : I → Card⦄,
    computes e (fun i => key (x i)) n → computes e (fun i => key (y i)) n →
    computes e (fun i => key (z i)) n →
    answers e (fun i => p (x i) (y i) (z i)) (n+24)

theorem via {p : Check} {r} (u : made r 0)
    (h : ∀ x y z, r (key x) (key y) ↔ p x y z) : expresses p := by
  intro I e n x y z f g _
  exact ((computes.test u f g).raise (by omega)).change (fun i => h _ _ _)

theorem joint {p : Check} {r} (u : made r 0)
    (h : ∀ x y z, r (.pair (key x) (key y)) (key z) ↔ p x y z) : expresses p := by
  intro I e n x y z f g t
  exact ((computes.test u (f.join g) t).raise (by omega)).change (fun i => h _ _ _)

theorem viaArc {A : Type v} (f g : A → Card) {p : Check}
    (u : made (arc (fun t => key (f t)) (fun t => key (g t))) 0)
    (h : ∀ x y z, p x y z ↔ ∃ i, x = f i ∧ y = g i) : expresses p := by
  refine via u ?_
  intro x y z
  rw [h]
  exact exists_congr fun _ => and_congr
    ⟨fun a => faithful a,congrArg key⟩ ⟨fun a => faithful a,congrArg key⟩

theorem viaBoth {A : Type v} {B : Type w} (f : A → Card) (g : B → Card) (l : A → B → Card)
    {p : Check}
    (u : made (both (fun t => key (f t)) (fun t => key (g t)) (fun i j => key (l i j))) 0)
    (h : ∀ x y z, p x y z ↔ ∃ i j, x = f i ∧ y = g j ∧ z = l i j) : expresses p := by
  refine joint u ?_
  intro x y z
  rw [h]
  constructor
  · rintro ⟨i,j,d,w⟩
    obtain ⟨a,b⟩ := Object.pair.inj d
    exact ⟨i,j,faithful a,faithful b,faithful w⟩
  rintro ⟨i,j,rfl,rfl,rfl⟩
  exact ⟨i,j,rfl,rfl⟩

theorem viaFixed {x} (v : fixed (key x) ∈ base) : expresses (Rooks.fixedCard x) := by
  intro I e n a b c r _ _
  exact ((r.same (pure v e)).raise (by omega)).change
    (fun _ => ⟨fun d => faithful d,congrArg key⟩)
end
end Locks

/- LocksNative -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}

def application (s : Size.{u}) : Rel := fun x y =>
  ∃ (v : Val.{u}) (A : Type u) (f : v.1 → A),
    x = .pair (key (s.dot f)) (.pair (key (s.showAt v)) (key (s.name A))) ∧
    y = key (s.dot (f v.2))

def attachList (s : Size.{u}) : Rel := fun x y =>
  ∃ (v : Val.{u}) (l : List v.1),
    x = .pair (key (s.showAt v)) (key (s.dot l)) ∧ y = key (s.dot (v.2::l))

theorem Zone.call (h : Zone s) : made (application s) 0 :=
  h.ops (by unfold application; simp [rules,Rooks.Size.dot])

theorem Zone.insert (h : Zone s) : made (attachList s) 0 :=
  h.ops (by unfold attachList; simp [rules,Rooks.Size.dot])

theorem Zone.listed (h : Zone s) : expresses (Rooks.insertAt s) := by
  refine joint h.insert ?_
  intro x y z
  constructor
  · rintro ⟨v,l,u,w⟩
    obtain ⟨a,b⟩ := Object.pair.inj u
    exact ⟨v,faithful a,l,faithful b,faithful w⟩
  rintro ⟨v,rfl,l,rfl,rfl⟩
  exact ⟨v,l,rfl,rfl⟩

theorem Zone.applied (h : Zone s) : expresses (Rooks.evaluate s) := by
  intro I e n x y z f g t
  let label := fun A => key (s.name A)
  have b := (f.shift label).join ((g.shift label).join (current e label))
  have p := computes.test h.call b (t.shift label)
  apply ((domain.some (P:=fun i A => application s
    (.pair (key (x i)) (.pair (key (y i)) (label A))) (key (z i))) h.types p).raise
    (by omega)).change
  intro i
  constructor
  · rintro ⟨_,v,A,l,d,w⟩
    obtain ⟨a,c⟩ := Object.pair.inj d
    exact ⟨v,put (l v.2),faithful (Object.pair.inj c).1,faithful w,l,faithful a,rfl⟩
  rintro ⟨v,w,a,b,l,d,r⟩
  refine ⟨w.1,v,w.1,l,?_,?_⟩
  · rw [a,d]
  rw [b,r]

theorem Zone.checks (h : Zone s) {p} (u : p ∈ Rooks.tests s) : expresses p := by
  simp [Rooks.tests] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaArc s.showAt (fun v => s.name v.1) (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact viaBoth s.name s.name (fun A B => s.name (A × B))
      (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact viaBoth s.showAt s.showAt (fun v w => s.dot (v.2,w.2))
      (h.ops (by simp [rules,Rooks.Size.dot])) (fun _ _ _ => Iff.rfl)
  · exact viaBoth s.name s.name (fun A B => s.name (A → B))
      (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact h.applied
  · exact viaArc s.name (fun A => s.name (List A))
      (h.ops (by simp [rules])) (fun _ _ _ => Iff.rfl)
  · exact viaArc s.name (fun A => s.dot ([] : List A))
      (h.ops (by simp [rules,Rooks.Size.dot])) (fun _ _ _ => Iff.rfl)
  exact h.listed
end
end Locks

/- LocksTranslation -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}

def crossed (s : Size.{u}) (t : Size.{max u v}) :=
  ∀ ⦃r⦄, r ∈ shift.{u,v} (fun x => key (s.showAt x)) (fun A => key (s.name A))
    (fun x => key (t.showAt x)) (fun A => key (t.name A)) → made r 0

theorem link01 : crossed.{0,1} Rooks.small Rooks.middle := by
  intro r h
  change r ∈ shift.{0,1} ground (fun A => first (put A)) first (fun A => second (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link02 : crossed.{0,2} Rooks.small Rooks.large := by
  intro r h
  change r ∈ shift.{0,2} ground (fun A => first (put A)) second (fun A => third (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link03 : crossed.{0,3} Rooks.small Rooks.upper := by
  intro r h
  change r ∈ shift.{0,3} ground (fun A => first (put A)) third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link12 : crossed.{1,2} Rooks.middle Rooks.large := by
  intro r h
  change r ∈ shift.{1,2} first (fun A => second (put A)) second (fun A => third (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link13 : crossed.{1,3} Rooks.middle Rooks.upper := by
  intro r h
  change r ∈ shift.{1,3} first (fun A => second (put A)) third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem link23 : crossed.{2,3} Rooks.large Rooks.upper := by
  intro r h
  change r ∈ shift.{2,3} second (fun A => third (put A)) third fourth at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,or_true]

theorem raised {p} (u : crossed.{u,v} s t) (h : p ∈ Rooks.lifts.{u,v} s t) : expresses p := by
  simp [Rooks.lifts] at h
  rcases h with rfl|rfl
  · exact viaArc s.name (fun A => t.name (ULift.{v} A)) (u (by simp [shift]))
      (fun _ _ _ => Iff.rfl)
  exact viaArc s.showAt (fun i => t.dot (ULift.up.{v} i.2))
    (u (by simp [shift,Rooks.Size.dot])) (fun _ _ _ => Iff.rfl)

theorem connection {t : Size.{u+1}} {p} (h : p ∈ Rooks.next s t)
    (q : arc (fun x => key (s.showAt x)) (fun x => key (t.dot x)) ∈ base)
    (v : fixed (key (t.name (Type u))) ∈ base) (w : fixed (key (t.name Val.{u})) ∈ base) :
    expresses p := by
  simp [Rooks.next] at h
  rcases h with rfl|rfl|rfl
  · exact viaArc s.showAt (fun x => t.dot x) (baseRule q) (fun _ _ _ => Iff.rfl)
  · exact viaFixed v
  exact viaFixed w

theorem primitives {p} (h : p ∈ Rooks.pieces) : expresses p := by
  simp [Rooks.pieces] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via eqRule (fun _ _ _ => ⟨fun t => faithful t,congrArg key⟩)
  · exact viaArc (fun i : Nat => Rooks.small.dot i) (fun i => Rooks.small.dot (i+1))
      (baseRule (show successor ∈ _ from by simp [base])) (fun _ _ _ => Iff.rfl)
  all_goals
    refine viaFixed ?_
    simp [base,key,Rooks.small,Rooks.Size.dot,natural,put]

theorem interpret {p} (h : p ∈ Rooks.checks) : expresses p := by
  simp only [Rooks.checks,List.mem_append] at h
  rcases h with h|d
  case inr => exact raised link23 d
  rcases h with h|d
  case inr => exact raised link13 d
  rcases h with h|d
  case inr => exact raised link12 d
  rcases h with h|d
  case inr => exact raised link03 d
  rcases h with h|d
  case inr => exact raised link02 d
  rcases h with h|d
  case inr => exact raised link01 d
  rcases h with h|d
  case inr =>
    refine connection d ?_ ?_ ?_ <;>
      simp [base,key,Rooks.Size.dot,Rooks.large,Rooks.upper,put]
  rcases h with h|d
  case inr =>
    refine connection d ?_ ?_ ?_ <;>
      simp [base,key,Rooks.Size.dot,Rooks.middle,Rooks.large,put]
  rcases h with h|d
  case inr =>
    refine connection d ?_ ?_ ?_ <;>
      simp [base,key,Rooks.Size.dot,Rooks.small,Rooks.middle,put]
  rcases h with (((w|w)|w)|w)|w
  · exact primitives w
  · exact zone0.checks w
  · exact zone1.checks w
  · exact zone2.checks w
  exact zone3.checks w
end
end Locks

/- LocksGames -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Game)
variable {I : Type 5} {e : I → Object} {t : I → Rooks.Table} {n j m : Nat}

def names (e : I → Object) (j : Nat) (t : I → Rooks.Table) (n : Nat) :=
  ∀ i, i < j → computes e (fun a => key (t a i)) n

theorem names.more (q : names e j t n) :
    names (attach e key) (j+1) (fun v => Rooks.push v.2 (t v.1)) (n+1) := by
  intro i h
  cases i with
  | zero => exact (current e key).raise (Nat.zero_le _)
  | succ i => exact (q i (Nat.lt_of_succ_lt_succ h)).shift key

theorem games {g : Game} (s : g ∈ Rooks.stock j m) (q : names e j t n) :
    answers e (fun a => Rooks.win g (t a)) (n + 24 + 8*m) := by
  induction m generalizing I e j n g t with
  | zero =>
    simp only [Rooks.stock,Rooks.openings,List.mem_flatMap,List.mem_map,List.mem_range] at s
    obtain ⟨c,w,i,x,j,y,k,z,rfl⟩ := s
    exact interpret w (q _ x) (q _ y) (q _ z)
  | succ m ih =>
    rw [Rooks.stock] at s
    rcases List.mem_append.mp s with a|a
    · rcases List.mem_append.mp a with h|h
      · exact (ih h q).raise (by omega)
      obtain ⟨l,b,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,d,rfl⟩ := List.mem_map.mp h
      exact (((ih b q).not.or (ih d q).not).raise (by omega))
    obtain ⟨f,b,rfl⟩ := List.mem_map.mp a
    exact (domain.some (P:=fun i x => ¬Rooks.win f (Rooks.push x (t i)))
      cardDomain (ih b q.more).not).raise (by omega)

theorem readBinary {p} (h : Spectrum.binary p) {a b : I → Nat}
    (l : computes e (fun i => natural (a i)) n) (r : computes e (fun i => natural (b i)) n) :
    answers e (fun i => p (a i) (b i)) (n + 24 + 8*Rooks.rounds) := by
  obtain ⟨g,d,t⟩ := h
  have u : names e 2 (fun i => Rooks.start (a i) (b i)) n := by
    intro k _
    cases k with
    | zero => exact l
    | succ _ => exact r
  exact (games d u).change fun _ => t _ _
end
end Locks

/- LocksActions -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}

abbrev data (s : Size.{u}) (x : Val.{u}) := key (s.showAt x)

abbrev kind (s : Size.{u}) (A : Type u) := key (s.name A)
variable {a b : I → Val.{v}} {c : Size.{v}} {A B : I → Type v}

theorem Zone.kindOf (h : Zone c) (q : computes e (fun i => data c (a i)) n) :
    computes e (fun i => kind c (a i).1) (n+1) :=
  applyArc h.points (l:=fun x => kind c x.1) (h.ops (by simp [rules,kind])) q

theorem Zone.sequence (h : Zone c) (q : computes e (fun i => kind c (A i)) n) :
    computes e (fun i => kind c (List (A i))) (n+1) :=
  applyArc h.tags (l:=fun x => kind c (List x)) (h.ops (by simp [rules,kind])) q

theorem Zone.nil (h : Zone c) (q : computes e (fun i => kind c (A i)) n) :
    computes e (fun i => data c (put ([] : List (A i)))) (n+1) :=
  applyArc h.tags (l:=fun x => data c (put ([] : List x))) (h.ops (by simp [rules,data])) q

theorem Zone.products (h : Zone c) (q : computes e (fun i => kind c (A i)) n)
    (r : computes e (fun i => kind c (B i)) m) :
    computes e (fun i => kind c (A i × B i)) (max n m+4) :=
  applyBoth h.tags h.tags (l:=fun x y => kind c (x × y)) (h.ops (by simp [rules,kind])) q r

theorem Zone.arrow (h : Zone c) (q : computes e (fun i => kind c (A i)) n)
    (r : computes e (fun i => kind c (B i)) m) :
    computes e (fun i => kind c (A i → B i)) (max n m+4) :=
  applyBoth h.tags h.tags (l:=fun x y => kind c (x → y)) (h.ops (by simp [rules,kind])) q r

theorem Zone.pair (h : Zone c) (q : computes e (fun i => data c (a i)) n)
    (r : computes e (fun i => data c (b i)) m) :
    computes e (fun i => data c (put ((a i).2,(b i).2))) (max n m+4) :=
  applyBoth h.points h.points (l:=fun x y => data c (put (x.2,y.2)))
    (h.ops (by simp [rules,data])) q r

theorem Zone.cons (h : Zone c) {l : ∀ i, List (a i).1}
    (q : computes e (fun i => data c (a i)) n)
    (r : computes e (fun i => data c (put (l i))) m) :
    computes e (fun i => data c (put ((a i).2::l i))) (max n m+4) := by
  apply computes.raise
  · apply computes.step (q.join r) h.insert
    intro i z
    constructor
    · rintro ⟨v,b,d,u⟩
      have g := h.points (Object.pair.inj d).1
      subst v
      have t := valEq (h.points (Object.pair.inj d).2)
      subst b
      exact u
    exact fun d => ⟨a i,l i,rfl,d⟩
  omega

theorem Zone.run (h : Zone c) {f : ∀ i, (a i).1 → (b i).1}
    (q : computes e (fun i => data c (a i)) n) (w : computes e (fun i => data c (b i)) m)
    (r : computes e (fun i => data c (put (f i))) k) :
    computes e (fun i => data c (put (f i (a i).2))) (max n (max m k) + 8) := by
  apply computes.raise
  · apply computes.step (r.join (q.join (h.kindOf w))) h.call
    intro i z
    constructor
    · rintro ⟨v,A,g,d,u⟩
      obtain ⟨v',w'⟩ := Object.pair.inj (Object.pair.inj d).2
      have t := h.points v'
      have s := h.tags w'
      subst v A
      have y := valEq (h.points (Object.pair.inj d).1)
      subst g
      exact u
    exact fun d => ⟨a i,(b i).1,f i,rfl,d⟩
  omega
end
end Locks

/- LocksSample -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}
open Distances (Sample Row)

abbrev Draft.{l} :=
  (Type l × Type l) × (Val.{l} × Val.{l}) × (Val.{l} × Val.{l})

def raw (s : Size.{u}) (r : Draft.{u}) :=
  Object.pair (.pair (kind s r.1.1) (kind s r.1.2))
    (.pair (.pair (data s r.2.1.1) (data s r.2.1.2))
           (.pair (data s r.2.2.1) (data s r.2.2.2)))

def ok (r : Draft.{u}) :=
  r.2.2.1.1 = (r.2.1.1.1 → r.2.1.2.1) ∧ r.2.2.2.1 = List r.2.1.1.1

def sketch (r : Sample.{u}) : Draft.{u} := ((r.α,r.β),(r.v,r.w),put r.fn,put r.seq)

def sheet (s : Size.{u}) (r : Sample.{u}) := raw s (sketch r)

theorem sketchOf {r : Draft.{u}} (u : ok r) : ∃ b, r = sketch b := by
  rcases r with ⟨⟨A,B⟩,⟨v,w⟩,⟨F,f⟩,L,l⟩
  change F = (v.1 → w.1) ∧ L = List v.1 at u
  obtain ⟨rfl,rfl⟩ := u
  exact ⟨⟨A,B,v,w,f,l⟩,rfl⟩

theorem Zone.wellShaped (h : Zone s) : answers (raw s) ok 16 := by
  have a := (computes.self (raw s)).right
  have l := h.kindOf a.left.left
  have r := h.kindOf a.left.right
  have u := h.kindOf a.right.left
  have v := h.kindOf a.right.right
  apply (((u.same (h.arrow l r)).and (v.same (h.sequence l))).raise (by decide)).change
  intro i
  exact and_congr ⟨fun e => h.tags e,congrArg (kind s)⟩
    ⟨fun e => h.tags e,congrArg (kind s)⟩

theorem Zone.sampled (h : Zone s) : domain (sheet s) 17 := by
  have q := h.objects.product h.objects
  have d : domain (raw s) 11 := (h.types.product h.types).product (q.product q)
  apply domain.where d h.wellShaped
  intro x
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨sketch r,rfl,rfl,rfl⟩
  rintro ⟨r,t,u⟩
  obtain ⟨b,rfl⟩ := sketchOf u
  exact ⟨b,t⟩

def row (r : Row) := Object.pair (natural r.index)
  (.pair (.pair (sheet Rooks.small r.a) (sheet Rooks.middle r.b))
    (.pair (sheet Rooks.large r.c) (sheet Rooks.upper r.d)))

theorem rowDomain : domain row 23 := by
  have q := natDomain.product ((zone0.sampled.product zone1.sampled).product
    (zone2.sampled.product zone3.sampled))
  apply q.equiv
  intro i
  constructor
  · rintro ⟨⟨n,⟨a,b⟩,c,d⟩,t⟩
    exact ⟨⟨n,a,b,c,d⟩,t⟩
  rintro ⟨r,t⟩
  exact ⟨(r.index,(r.a,r.b),r.c,r.d),t⟩
end
end Locks

/- LocksView -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}
open Distances (Sample Row Column pigment)

def rendered (p : Column) := ∃ f : Row → Card, (∀ i, p i = pigment (f i)) ∧
  computes row (fun i => key (f i)) 16
variable {a : Row → Sample.{u}} {v₀ : Val.{u} → Distances.Ink}
    {t₀ : Val.{u+1} → Distances.Ink}

structure Tray (s : Size.{u}) (a : Row → Sample.{u}) (v₀ : Val.{u} → Distances.Ink)
    (t₀ : Val.{u+1} → Distances.Ink) : Prop where
  here : Zone s
  showVal : ∀ x, v₀ x = pigment (s.showAt x)
  showType : ∀ A, t₀ (put A) = pigment (s.name A)
  get : computes row (fun i => sheet s (a i)) 3

theorem tray0 : Tray Rooks.small Row.a Distances.ink0 Distances.ink1 :=
  ⟨zone0,fun _ => rfl,fun _ => rfl,(computes.self row).right.left.left⟩

theorem tray1 : Tray Rooks.middle Row.b Distances.ink1 Distances.ink2 :=
  ⟨zone1,fun _ => rfl,fun _ => rfl,(computes.self row).right.left.right⟩

theorem tray2 : Tray Rooks.large Row.c Distances.ink2 Distances.ink3 :=
  ⟨zone2,fun _ => rfl,fun _ => rfl,(computes.self row).right.right.left⟩

theorem tray3 : Tray Rooks.upper Row.d Distances.ink3 Distances.ink4 :=
  ⟨zone3,fun _ => rfl,fun _ => rfl,(computes.self row).right.right.right⟩
variable {p : Column}

theorem Tray.points (d : Tray s a v₀ t₀) (h : p ∈ Distances.specimens a v₀) :
    rendered p := by
  have f := d.get.right.left.left
  have g := d.get.right.left.right
  have u := d.get.right.right.left
  have l := d.get.right.right.right
  simp [Distances.specimens] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,fun _ => d.showVal _,f.raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,g.raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,u.raise (by decide)⟩
  · have v := d.here.run (f:=fun i => (a i).fn) f g u
    exact ⟨_,fun _ => d.showVal _,v.raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,(d.here.pair f g).raise (by decide)⟩
  · exact ⟨_,fun _ => d.showVal _,l.raise (by decide)⟩
  · have v := d.here.cons (l:=fun i => (a i).seq) f l
    exact ⟨_,fun _ => d.showVal _,v.raise (by decide)⟩
  exact ⟨_,fun _ => d.showVal _,(d.here.nil d.get.left.left).raise (by decide)⟩
end
end Locks

/- LocksInk -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}
open Distances (Sample Row Column Ink pigment ink0 ink1 ink2 ink3 ink4)

inductive linked : Ink → Object → Prop where
  | low (v) : linked (ink0 v) (ground v)
  | mid (v) : linked (ink1 v) (first v)
  | high (v) : linked (ink2 v) (second v)
  | top (v) : linked (ink3 v) (third v)
  | full (v) : linked (ink4 v) (.literal 4 v)

theorem links (c : Card) : linked (pigment c) (key c) := by
  cases c with
  | low => exact .low _
  | mid => exact .mid _
  | high => exact .high _
  | top => exact .top _
  | sky => exact .full _

theorem linked.exact {i j x y} (a : linked i x) (b : linked j y) :
    x = y ↔ i = j := by
  cases a <;> cases b <;> simp only [ground,first,second,third,
    ink0,ink1,ink2,ink3,ink4,Object.literal.injEq,Prod.mk.injEq]
  all_goals
    constructor
    · rintro ⟨q,t⟩
      first | contradiction | exact ⟨q,t⟩ | exact ⟨q,by rw [ULift.up.inj (valEq t)]⟩
    · rintro ⟨q,t⟩
      first
      | contradiction
      | exact ⟨q,t⟩
      | exact ⟨q,by rw [Distances.packed (Distances.packed (Distances.packed (Distances.packed t)))]⟩
      | exact ⟨q,by rw [Distances.packed (Distances.packed (Distances.packed t))]⟩
      | exact ⟨q,by rw [Distances.packed (Distances.packed t)]⟩
      | exact ⟨q,by rw [Distances.packed t]⟩

def legible (p : Column) := ∃ f, (∀ i, linked (p i) (f i)) ∧ computes row f 16

theorem rendered.read {p} (a : rendered p) : legible p := by
  obtain ⟨f,h,d⟩ := a
  exact ⟨_,fun i => by rw [h]; exact links _,d⟩
end
end Locks

/- LocksColumns -/
namespace Locks
open Classical
noncomputable section
open Rooks (Card Check Size)
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
variable {s : Size.{u}} {t : Size.{max u v}}
open Distances (Sample Row Column Ink pigment ink0 ink1 ink2 ink3 ink4)
variable {a : Row → Sample.{u}} {v₀ : Val.{u} → Ink}
    {t₀ : Val.{u+1} → Ink} {p : Column}

theorem Tray.spaces (d : Tray s a v₀ t₀)
    (r : Val.{u} → Object) (h : ∀ x, linked (t₀ (put x)) (r x))
    (q : arc (data s) r ∈ base) (w : p ∈ Distances.spaces a t₀) : legible p := by
  have l := d.get.left.left
  have b := d.get.left.right
  have v := d.get.right.left.left
  have t := d.get.right.left.right
  simp [Distances.spaces] at w
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rendered.read ⟨_,fun _ => d.showType _,l.raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,b.raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.kindOf v).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.kindOf t).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.products l b).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.arrow l b).raise (by decide)⟩
  · exact rendered.read ⟨_,fun _ => d.showType _,(d.here.sequence l).raise (by decide)⟩
  exact ⟨_,fun i => h (a i).v,(applyArc d.here.points (baseRule q) v).raise (by decide)⟩

theorem Tray.promote (d : Tray s a v₀ t₀) {q : Val.{max u v} → Ink}
    {r : Val.{(max u v)+1} → Ink} {b} (z : Tray t b q r)
    (l : crossed.{u,v} s t) (w : p ∈ Distances.promoted.{u,v} a q r) : rendered p := by
  simp [Distances.promoted] at w
  rcases w with rfl|rfl
  · have g := applyArc d.here.points (l:=fun v' => key (t.dot (ULift.up.{v} v'.2)))
      (l (by simp [shift,Rooks.Size.dot])) d.get.right.left.left
    exact ⟨_,fun _ => z.showVal _,g.raise (by decide)⟩
  have g := applyArc d.here.tags (l:=fun A => key (t.name (ULift.{v} A)))
    (l (by simp [shift])) d.get.left.left
  exact ⟨_,fun _ => z.showType _,g.raise (by decide)⟩
end
end Locks

/- LocksAll -/
namespace Locks
open Classical
noncomputable section
open Distances (Column ink0 ink1 ink2 ink3 ink4)
variable {p : Column}

theorem constant {x y} (u : linked x y) (v : fixed y ∈ base) :
    legible (fun _ => x) := ⟨_,fun _ => u,(pure v row).raise (by decide)⟩

theorem stock (q : p ∈ Distances.standards) : legible p := by
  simp [Distances.standards] at q
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,fun _ => linked.low _,(computes.self row).left.raise (by decide)⟩
  · exact ⟨_,fun _ => linked.low _,(succ (computes.self row).left).raise (by decide)⟩
  · exact constant (.low (put (0 : Nat))) (by simp [base,natural])
  · exact constant (.low (put True)) (by simp [base])
  · exact constant (.low (put true)) (by simp [base])
  · exact constant (.low (put ())) (by simp [base])
  · exact constant (.mid (put Nat)) (by simp [base])
  · exact constant (.mid (put Prop)) (by simp [base])
  · exact constant (.mid (put Bool)) (by simp [base])
  · exact constant (.mid (put Unit)) (by simp [base])
  · exact constant (.high (put Type)) (by simp [base])
  · exact constant (.high (put Val.{0})) (by simp [base])
  · exact constant (.top (put (Type 1))) (by simp [base])
  · exact constant (.top (put Val.{1})) (by simp [base])
  · exact constant (links (.sky (Type 2))) (by simp [key,base])
  · exact constant (links (.sky Val.{2})) (by simp [key,base])

theorem allColumns (q : p ∈ Distances.columns) : legible p := by
  simp only [Distances.columns,List.mem_append] at q
  rcases q with q|v
  case inr => exact (tray2.promote tray3 link23 v).read
  rcases q with q|v
  case inr => exact (tray1.promote tray3 link13 v).read
  rcases q with q|v
  case inr => exact (tray1.promote tray2 link12 v).read
  rcases q with q|v
  case inr => exact (tray0.promote tray3 link03 v).read
  rcases q with q|v
  case inr => exact (tray0.promote tray2 link02 v).read
  rcases q with q|v
  case inr => exact (tray0.promote tray1 link01 v).read
  rcases q with q|v
  case inr =>
    exact tray3.spaces (fun t => .literal 4 (put t)) (fun _ => .full _)
      (show arc third (fun t => Object.literal 4 (put t)) ∈ base from by simp [base]) v
  rcases q with q|v
  case inr =>
    exact tray2.spaces (fun t => third (put t)) (fun _ => .top _)
      (show arc second (fun t => third (put t)) ∈ base from by simp [base]) v
  rcases q with q|v
  case inr =>
    exact tray1.spaces (fun t => second (put t)) (fun _ => .high _)
      (show arc first (fun t => second (put t)) ∈ base from by simp [base]) v
  rcases q with q|v
  case inr =>
    exact tray0.spaces (fun t => first (put t)) (fun _ => .mid _)
      (show arc ground (fun t => first (put t)) ∈ base from by simp [base]) v
  rcases q with (((h|h)|h)|h)|h
  · exact stock h
  · exact (tray0.points h).read
  · exact (tray1.points h).read
  · exact (tray2.points h).read
  exact (tray3.points h).read
end
end Locks

/- LocksMatrix -/
namespace Locks
open Classical
noncomputable section
universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}
open Distances (Table Row Position read legal columns matrix extend twin)

theorem answers.finite {A : Type v} (l : List A) {P : I → A → Prop}
    (s : ∀ x ∈ l, answers e (fun i => P i x) n) :
    answers e (fun i => ∀ x ∈ l, P i x) (n+l.length+3) := by
  induction l with
  | nil => exact ((answers.true e).raise (by omega)).change fun _ => by simp
  | cons x l ih =>
    have h := (s x List.mem_cons_self).and (ih (fun y u => s y (List.mem_cons_of_mem _ u)))
    exact (h.raise (by rw [List.length_cons]; omega)).change fun _ => by simp

def access (e : I → Object) (m : Nat) (a : I → Table) (n : Nat) :=
  ∀ i, i < m → computes e (fun t => row (a t i)) n
variable {a b : I → Table}

def cells (m : Nat) := (List.range m).flatMap fun i => columns.map fun c => (i,c)

theorem inCells {p} : p ∈ cells m ↔ legal m p := by
  rcases p with ⟨i,f⟩
  simp [cells,legal]

theorem cellCount (m) : (cells m).length = 92*m := by
  have t (l : List Nat) :
      (l.flatMap fun i => columns.map fun c => (i,c)).length = 92*l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,Distances.width,Nat.mul_succ,Nat.add_comm]
  simp [cells,t]

theorem access.compare (u : access e m a n) (p q : Position) (l : legal m p) (r : legal m q) :
    answers e (fun i => read (a i) p = read (a i) q) (n+23) := by
  obtain ⟨f,w,t⟩ := allColumns l.2
  obtain ⟨g,v,s⟩ := allColumns r.2
  have a₀ := (u _ l.1).bind (t.pull (fun i => a i p.1))
  have a₁ := (u _ r.1).bind (s.pull (fun i => a i q.1))
  exact ((a₀.same a₁).raise (by omega)).change fun i => (w _).exact (v _)

theorem sameMatrix {a b : Table} :
    (∀ p ∈ cells m, ∀ q ∈ cells m, (read a p = read a q ↔ read b p = read b q)) ↔
      matrix m a = matrix m b := by
  constructor
  · intro h
    funext p
    apply propext
    constructor
    · rintro ⟨s,t,w⟩
      exact ⟨s,t,(h _ (inCells.mpr s) _ (inCells.mpr t)).mp w⟩
    rintro ⟨s,t,w⟩
    exact ⟨s,t,(h _ (inCells.mpr s) _ (inCells.mpr t)).mpr w⟩
  intro h p r q s
  have w := congrFun h (p,q)
  simpa only [matrix,inCells.mp r,inCells.mp s,true_and] using Iff.of_eq w

theorem baseCase (u : access e m a n) (v : access e m b n) :
    answers e (fun i => twin m 0 (a i) (b i)) (n+184*m+33) := by
  have t := answers.finite (e:=e) (P:=fun i p => ∀ q ∈ cells m,
    (read (a i) p = read (a i) q ↔ read (b i) p = read (b i) q)) (cells m)
    (fun p h => answers.finite (P:=fun i q =>
      (read (a i) p = read (a i) q ↔ read (b i) p = read (b i) q)) (cells m)
      (fun q r => (u.compare p q (inCells.mp h) (inCells.mp r)).iff
        (v.compare p q (inCells.mp h) (inCells.mp r))))
  exact (t.raise (by rw [cellCount]; omega)).change fun _ => sameMatrix
end
end Locks

/- LocksExtend -/
namespace Locks
open Classical
noncomputable section
open Distances (Table Row extend twin impression)
variable {I : Type 5} {e : I → Object} {m n h : Nat} {a b : I → Table}

theorem access.add (u : access e m a n) :
    access (attach e row) (m+1) (fun j => extend (a j.1) j.2) (n+1) := by
  intro i z
  cases i with
  | zero => exact (current e row).raise (Nat.zero_le _)
  | succ i => exact (u _ (Nat.lt_of_succ_lt_succ z)).shift row

theorem access.wait (u : access e m a n) :
    access (attach e row) m (fun j => a j.1) (n+1) :=
  fun _ h => (u _ h).shift row

def covers (m h : Nat) (a b : Table) :=
  ∀ r, ∃ s, twin (m+1) h (extend a r) (extend b s)

theorem equivalent {a b : Table} :
    covers m h a b ∧ covers m h b a ↔ twin m (h+1) a b := by
  constructor
  · rintro ⟨u,v⟩
    change (fun s => ∃ r, impression (m+1) (extend a r) h = s) =
      (fun s => ∃ r, impression (m+1) (extend b r) h = s)
    funext t
    apply propext
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨s,d⟩ := u r
      exact ⟨_,d.rev⟩
    rintro ⟨r,rfl⟩
    obtain ⟨s,d⟩ := v r
    exact ⟨_,d.rev⟩
  exact fun w => ⟨w.more,w.rev.more⟩

def depth (n m h : Nat) := n + 184*m + 33 + 200*h

def readable (h : Nat) :=
  ∀ ⦃I : Type 5⦄ ⦃e : I → Object⦄ ⦃m n⦄ ⦃a b : I → Table⦄, access e m a n → access e m b n →
    answers e (fun i => twin m h (a i) (b i)) (depth n m h)

theorem oneSide (d : readable h) (u : access e m a n) (v : access e m b n) :
    answers e (fun i => covers m h (a i) (b i)) (depth n m h + 199) := by
  have h₁ := d u.add.wait v.wait.add
  have e₀ := rowDomain.some (P:=fun p : I × Row => fun s =>
    twin (m+1) h (extend (a p.1) p.2) (extend (b p.1) s)) h₁
  exact (rowDomain.every (P:=fun i r => ∃ s, twin (m+1) h (extend (a i) r) (extend (b i) s)) e₀).raise
    (by unfold depth; omega)

theorem everyLayer (h) : readable h := by
  induction h with
  | zero =>
    intro I e m n a b p q
    exact baseCase p q
  | succ h ih =>
    intro I e m n a b p q
    exact (((oneSide ih p q).and (oneSide ih q p)).raise (by unfold depth; omega)).change
      (fun _ => equivalent)
end
end Locks

/- LocksOrigin -/
namespace Locks
open Classical
noncomputable section
open Rooks (Size)
open Distances (Sample Row origin)
universe u v
variable {I : Type u} {e : I → Object} {s : Size.{v}}

theorem link00 : crossed.{0,0} Rooks.small Rooks.small := by
  intro r h
  change r ∈ shift.{0,0} ground (fun A => first (put A)) ground (fun A => first (put A)) at h
  change r ∈ operations
  simp only [operations,List.mem_append,h,true_or,or_true]

theorem neutralCode (d : Zone s) (l : crossed.{0,v} Rooks.small s) (e : I → Object) :
    computes e (fun _ => sheet s Distances.neutral) 12 := by
  have z : computes e (fun _ => data Rooks.small (put 0)) 0 :=
    pure (show fixed (natural 0) ∈ base by simp [base]) e
  have y := applyArc zone0.points (l:=fun v' => key (s.dot (ULift.up.{v} v'.2)))
    (l (by simp [shift,Rooks.Size.dot])) z
  have t := d.kindOf y
  have q : computes e (fun _ => data s (put (fun _ : ULift.{v} Nat => ULift.up.{v} 0))) 2 :=
    applyArc d.points (l:=fun x => data s (put (fun _ : x.1 => x.2)))
      (d.ops (by simp [rules,data])) y
  exact ((t.join t).join ((y.join y).join (q.join (d.nil t)))).raise (by decide)

theorem originCode {a : I → Nat} {n} (h : computes e (fun i => natural (a i)) n) :
    computes e (fun i => row (origin (a i))) (n+21) := by
  have r := (neutralCode zone0 link00 e).join (neutralCode zone1 link01 e)
  have t := (neutralCode zone2 link02 e).join (neutralCode zone3 link03 e)
  exact (h.join (r.join t)).raise (by omega)

def observation := 240 + 200 * Distances.layers

theorem appearance {I : Type 5} {e : I → Object} {a b : I → Nat} {n}
    (h : computes e (fun i => natural (a i)) n) (g : computes e (fun i => natural (b i)) n) :
    answers e (fun i => Distances.pattern (a i) (b i)) (n+observation) := by
  have u : access e 1 (fun i _ => origin (a i)) (n+21) := fun _ _ => originCode h
  have v : access e 1 (fun i _ => origin (b i)) (n+21) := fun _ _ => originCode g
  exact (everyLayer Distances.layers u v).raise (by unfold observation depth; omega)
end
end Locks

/- LocksRare -/
namespace Locks
open Classical
noncomputable section
open Distances (pattern rare)
variable {I : Type 5} {e : I → Object} {n : Nat} {x : I → Nat}

theorem rarity (r : computes e (fun i => natural (x i)) n) :
    answers e (fun i => rare pattern (x i)) (n+observation+24) := by
  have a := (r.shift natural).shift natural
  have b := (current (attach e natural) natural).raise (show 0 ≤ n+2 by omega)
  have k := (current e natural).shift natural
  have p := (appearance a b).imp (le b k)
  have u := natDomain.every (P:=fun i : I × Nat => fun j =>
    pattern (x i.1) j → j ≤ i.2) p
  have t := natDomain.some (P:=fun i k => ∀ j, pattern (x i) j → j ≤ k) u
  apply (t.raise (by omega)).change
  intro i
  exact ⟨fun ⟨k,h⟩ => ⟨k+1,fun j z => Nat.lt_succ_of_le (h j z)⟩,
    fun ⟨k,h⟩ => ⟨k,fun j z => Nat.le_of_lt (h j z)⟩⟩

theorem wide : ∃ d, rare pattern d ∧ Distances.palette ≤ d+1 := by
  have hi : 256 ≤ Distances.palette := TreeColors.ninetySixthLarge
  by_cases a : ∃ d, rare pattern d ∧ Distances.palette ≤ d+1
  · exact a
  have u : ∀ d, rare pattern d → d < Distances.palette-1 := by
    intro d h
    have v := Nat.lt_of_not_ge (fun z => a ⟨d,h,z⟩)
    omega
  have t := Distances.optimum.2 _ _ (Distances.wheel (by omega) u)
  omega
end
end Locks

/- LocksBlock -/
namespace Locks
open Classical
noncomputable section
set_option maxRecDepth 4096
open Distances (pattern rare)

def block (f : Nat → Nat) (i j : Nat) :=
  ∃ d, rare pattern d ∧ i ≤ f (d+1) ∧ j ≤ f (d+1)

theorem blockLocal (f : Nat → Nat) : ∃ k, localTo (block f) k := by
  obtain ⟨u,h⟩ := Distances.cut
  obtain ⟨k,t⟩ := Distances.finiteRange (fun j => f (j+1)) u
  refine ⟨k,?_⟩
  rintro i j ⟨d,r,a,b⟩
  have e := t d (h d r)
  exact ⟨Nat.lt_of_le_of_lt a e,Nat.lt_of_le_of_lt b e⟩

abbrev Input := ULift.{5} (Nat × Nat)

def input (i : Input) := (natural i.down.1).pair (natural i.down.2)

theorem extract {n} {g : Gate} (a : answers input (fun i => g i.down.1 i.down.2) n)
    (u : n+3 ≤ budget) : g ∈ authorizations := by
  obtain ⟨r,d,h⟩ := a
  have t := (leftRule.rev.seq (d.inter rightRule)).raise (m:=budget) (by omega)
  refine List.mem_map.mpr ⟨_,t,?_⟩
  funext i j
  apply propext
  constructor
  · rintro ⟨v,⟨a,rfl⟩,b,c⟩
    obtain ⟨w,q⟩ := c
    have e := (Object.pair.inj q).2
    subst a
    exact (h (ULift.up (i,j)) _).mp b
  intro w
  exact ⟨_,⟨_,rfl⟩,(h (ULift.up (i,j)) _).mpr w,_,rfl⟩

def expense := observation + 8*Rooks.rounds + 64

theorem within : expense+3 ≤ budget := by decide

theorem admitted {f : Nat → Nat} (q : Spectrum.binary (fun i j => i ≤ f (j+1))) :
    block f ∈ authorizations := by
  apply extract _ within
  have a := ((computes.self input).left).shift natural
  have b := ((computes.self input).right).shift natural
  have c := current input natural
  have d := c.raise (show 0 ≤ 2 by decide)
  have l := (rarity c).and ((readBinary q a d).and (readBinary q b d))
  exact (natDomain.some (P:=fun (z : Input) t =>
    rare pattern t ∧ z.down.1 ≤ f (t+1) ∧ z.down.2 ≤ f (t+1)) l).raise
      (by unfold expense; omega)

theorem fullBlock {f : Nat → Nat} (q : Spectrum.binary (fun i j => i ≤ f (j+1))) {d}
    (u : rare pattern d) : complete authorizations (f (d+1) + 1) :=
  fun _ _ i j => ⟨block f,admitted q,blockLocal f,d,u,Nat.le_of_lt_succ i,Nat.le_of_lt_succ j⟩

theorem groupBound {f : Nat → Nat} (q : Spectrum.binary (fun i j => i ≤ f (j+1))) :
    ∃ n, Distances.palette ≤ n ∧ factorial (f n+1) ≤ total := by
  obtain ⟨d,t,u⟩ := wide
  exact ⟨_,u,lower (fullBlock q t)⟩
end
end Locks

/- StrataThreshold -/
namespace Strata
open Classical
noncomputable section
open Spectrum (Map)

abbrev Update := Map → Map

def levels (V : Update → Update) (U : Update) : Nat → Update
  | 0 => U
  | n+1 => V (levels V U n)

def ring (V : Update → Update) (U : Update) (T : Map) (p : Nat → Nat) (x : Nat) :=
  levels V U (p x) T p x

def peak := ring (ring Spectrum.chorus) (Spectrum.chorus Cadence.sweep) Cadence.flight

def threshold (p : Nat → Nat) (x : Nat) := p (peak (Spectrum.roof p) x + 2)

def pass (Y : Type 2) (i j : Nat) :=
  ∃ p, Harmonics.traceOf Y p ∧ i ≤ threshold p (j+1)

def limit (x : Nat) := threshold Kinetic.pulse x

theorem passes (i j) : (∃ Y, pass Y i j) ↔ i ≤ limit (j+1) := by
  constructor
  · rintro ⟨Y,p,t,h⟩
    rw [← (Harmonics.traceExactly _).mp ⟨Y,t⟩] at h
    exact h
  intro h
  obtain ⟨Y,t⟩ := (Harmonics.traceExactly _).mpr rfl
  exact ⟨Y,_,t,h⟩
end
end Strata

/- HarmonicsStrata -/
namespace Harmonics
open Classical FlatTables
noncomputable section
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Gate Form Desk.with Fed

theorem Gate.st_levels {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires Clock (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))))))) e (fun _ _ => @Strata.levels) 300 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h7 := h4.map (h3.map (Form.num.map h3))
    let h8 := e.with h7
    let h9 := h8.with h4
    let h10 := h9.with h3
    let h13 := ((h7.here e).under h4).under h3
    let h15 := (h4.here h8).under h3
    let h17 := h3.here h9
    let h24 := h10.with Form.num
    let h26 := h15.under Form.num
    let h29 := ((h13.under Form.num).ap h26).ap (h17.under Form.num)
    let h30 := Form.num.here h10
    let h38 := h4.every (h3.every (Form.num.every ((h29.ap (h30.succ)).test (h26.ap (h29.ap h30)))))
    refine h7.solve ((h4.every (h3.every ((((h13.ap h15).ap h17).ap (Gate.nat 0 h10)).test h17))).and h38) ?_
    intro Y i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext u v k
      induction k with
      | zero => exact (a u v).symm
      | succ k h => rw [Strata.levels.eq_2,b,← h]
    rintro rfl
    exact ⟨Strata.levels.eq_1,Strata.levels.eq_2⟩
  decide

theorem Gate.st_ring {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))) (wires (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock))) (wires (wires (wires Clock Clock) (wires Clock Clock)) (wires (wires Clock Clock) (wires Clock Clock)))))) e (fun _ _ => @Strata.ring) 1150 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := h1.map h1
    let h3 := h2.map h2
    let h4 := h3.map h3
    let h5 := e.with h4
    let h6 := h5.with h3
    let h7 := h6.with h2
    let h8 := h7.with h1
    let h16 := (Gate.st_levels (h8.with Form.num)).ap (((((h4.here e).under h3).under h2).under h1).under Form.num)
    let h23 := (h1.here h7).under Form.num
    let h24 := Form.num.here h8
    let h29 := ((h2.here h6).under h1).under Form.num
    let h32 := ((((h16.ap ((((h3.here h5).under h2).under h1).under Form.num)).ap (h23.ap h24)).ap h29).ap h23).ap h24
    exact (h4.abstract h4 (h3.abstract h3 (h2.abstract h2 (h1.abstract h1 (Form.num.abstract Form.num h32)))))
  decide

theorem Gate.st_peak {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Strata.peak) 1300 := by
  apply Gate.grow
  · let h1 := Gate.st_ring e
    let h2 := Gate.sp_chorus e
    exact (((h1.ap (h1.ap h2)).ap (h2.ap (Gate.cad_sweep e))).ap (Gate.cad_flight e))
  decide

theorem Gate.st_threshold {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires (wires Clock Clock) (wires Clock Clock))) e (fun _ _ => @Strata.threshold) 1450 := by
  apply Gate.grow
  · let h1 := Form.num.map Form.num
    let h2 := e.with h1
    let h3 := h2.with Form.num
    let h5 := (h1.here e).under Form.num
    let h14 := Gate.nat 2 h3
    let h15 := ((Gate.l_add h3).ap (((Gate.st_peak h3).ap ((Gate.sp_roof h3).ap h5)).ap (Form.num.here h2))).ap h14
    exact (h1.abstract h1 (Form.num.abstract Form.num (h5.ap h15)))
  decide

theorem Gate.st_pass {I : Sorts.{u}} [Pass I] (e : Desk I) :
    Gate (F:=(wires Clock (wires Clock Flag))) e (fun Y _ => @Strata.pass Y) 3100 := by
  apply Gate.grow
  · let h1 := e.with Form.num
    let h2 := h1.with Form.num
    let h3 := Form.num.map Form.num
    let h4 := h2.with h3
    let h6 := h3.here h2
    let h20 := ((Gate.l_add h4).ap ((Form.num.here h1).under h3)).ap (Gate.nat 1 h4)
    let h21 := ((Gate.st_threshold h4).ap h6).ap h20
    let h22 := ((Gate.l_le h4).ap (((Form.num.here e).under Form.num).under h3)).ap h21
    let h26 := Form.num.map Form.truth
    exact (Form.num.abstract h26 (Form.num.abstract Form.truth (h3.some (((Gate.l_traceOf h4).ap h6).and h22))))
  decide
end
end Harmonics

/- StrataGain -/
namespace Strata
open Classical
noncomputable section
open Chime TreeColors Spectrum

theorem game : Spectrum.binary (fun i j => i ≤ limit (j+1)) :=
  fromBox pass (Harmonics.Gate.st_pass Harmonics.desk Harmonics.Form.num) _ passes

theorem countPermutations :
    ∃ n, ninetySixthEntry ≤ n ∧ Locks.factorial (limit n + 1) ≤ ninetySeventhEntry :=
  Locks.groupBound game

structure grows (V : Update → Update) : Prop where
  again : ∀ {U}, pushes U → pushes (V U)
  margin : ∀ {U T p x}, pushes U → rising T → fast p → 256 ≤ x →
    2 * U T p x < V U T p x
variable {T : Map} {U : Update} {V : Update → Update} {p q : Rate} {x y n m : Nat}

theorem grows.each (g : grows V) (l : pushes U) (i) : pushes (levels V U i) := by
  induction i with
  | zero => exact l
  | succ _ ih => exact g.again ih

theorem grows.ordered (g : grows V) (l : pushes U) (u : rising T)
    (s : fast p) (h : 256 ≤ x) (d : n ≤ m) :
    levels V U n T p x ≤ levels V U m T p x := by
  induction d with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have a := g.margin (g.each l j) u s h
    rw [levels]
    omega

theorem grows.dominates (g : grows V) (l : pushes U) (u : rising T) (s : fast p)
    (h : 256 ≤ x) (d : n < p x) :
    2 * levels V U n T p x < ring V U T p x :=
  Nat.lt_of_lt_of_le (g.margin (g.each l n) u s h) (g.ordered l u s h (n:=n+1) d)

theorem grows.next (g : grows V) : grows (ring V) where
  again l := {
    rise := fun u p s x h => (g.each l (p x)).rise u p s x h
    carry := fun u v p q s t a x y h b => Nat.le_trans
      ((g.each l (p x)).carry u v p q s t a x y h b)
      (g.ordered l u t (Nat.le_trans h b) (a _ _ h b))
    margin := fun u s h => (g.each l _).margin u s h
  }
  margin l u s h := g.dominates l u s h (n:=0) (by have := s _ h; omega)

theorem base : grows chorus where
  again := fun u => u.more
  margin := by
    intro U T p x l u s h
    have v := s _ h
    exact l.gain u s h (n:=1) (by omega)

theorem swift : rising peak :=
  (base.next.next.again diagonal.more).rise Cadence.takesOff

theorem liftsPeak : lifts peak :=
  (base.next.next.again diagonal.more).carry Cadence.takesOff Cadence.carries

theorem measure : Spectrum.pays (peak (ArrowRows.step (Summit.count Summit.rank96))) limit :=
  Spectrum.measured.raise liftsPeak swift
end
end Strata

/- StrataVictory -/
namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetySeventhCount : ∃ l, Locks.exactList Locks.authorizations l ∧
    ninetySeventhEntry = l.length := Locks.enumeration _

theorem ninetySeventhAll (n) :
    (Locks.arrangements n).Nodup ∧ (Locks.arrangements n).length = Locks.factorial n ∧
      ∀ f, f ∈ Locks.arrangements n ↔ Locks.acts n f :=
  ⟨Locks.noRepeat n,Locks.many n,Locks.all n⟩

theorem ninetySeventhExact {l n} (u : Locks.complete l n) (v : Locks.limits l n) :
    Locks.order l = Locks.factorial n := Locks.exactOrder u v

theorem ninetySeventhColumns {p} (h : p ∈ Distances.columns) :
    Locks.legible p := Locks.allColumns h

theorem ninetySeventhBudget : Locks.operations.length = 79 ∧ Locks.expense + 3 ≤ Locks.budget :=
  ⟨Locks.budgetSize,Locks.within⟩

theorem ninetySeventhAdmission : Locks.block Strata.limit ∈ Locks.authorizations :=
  Locks.admitted Strata.game

theorem ninetySeventhSize :
    ∃ n, ninetySixthEntry ≤ n ∧ Locks.factorial (Strata.limit n + 1) ≤ ninetySeventhEntry :=
  Strata.countPermutations

theorem ninetySeventhFactor {n m} (h : n ≤ m) : Locks.factorial n ≤ Locks.factorial m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
namespace Summit

def rank97 := Strata.peak (step (count rank96))

theorem factorial97 {x} (w : fits x ninetySixthEntry) :
    Locks.factorial (2^(step (count rank97) x) + 2) ≤ ninetySeventhEntry := by
  obtain ⟨n,u,v⟩ := ninetySeventhSize
  have t := Strata.measure ⟨w.1,Nat.le_trans w.2 u⟩
  exact Nat.le_trans (ninetySeventhFactor (Nat.succ_le_succ t)) v

theorem measured97 {x} (w : fits x ninetySixthEntry) :
    2^(step (count rank97) x) < ninetySeventhEntry :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (Nat.le_trans
    (Locks.enough (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _))) (factorial97 w))

theorem transfer97 {x} (w : fits x ninetySixthEntry) :
    fits (step (count rank97) x) ninetySeventhEntry ∧
    step (count rank97) x < ninetySeventhEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured97 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank97 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem ninetySeventhJump :
    repeatOp unit (Summit.count Summit.rank97 ninetySixthEntry) ninetySixthEntry < ninetySeventhEntry :=
  (Summit.transfer97 ⟨ninetySixthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetySeventhWins : ninetySixthEntry < ninetySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetySixthLarge))
    (Fresh.single ninetySixthLarge PlotScale.ninetySeventhJump)

theorem ninetySeventhLarge : 256 ≤ ninetySeventhEntry :=
  Nat.le_trans ninetySixthLarge (Nat.le_of_lt ninetySeventhWins)
end
end TreeColors
