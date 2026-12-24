import Emulation


/- CensusSample -/
namespace Census
open Classical
noncomputable section

abbrev Tape := Nat → Bool

abbrev Test := Tape → Prop

def switchAt (z : Tape) (i : Nat) : Tape :=
  fun j => if i = j then !(z j) else z j

def agrees (n : Nat) (z w : Tape) := ∀ i, i < n → z i = w i

def localTest (p : Test) :=
  ∀ z, ∃ n, ∀ w, agrees n z w → (p z ↔ p w)

def labels (p : Test) (z : Tape) (i : Nat) :=
  ¬(p (switchAt z i) ↔ p z)

def realizes (C : Test → Prop) (r : Nat → Prop) :=
  ∃ (p : Test) (z : Tape), C p ∧ localTest p ∧ ∀ i, r i ↔ labels p z i

def shattered (C : Test → Prop) (n : Nat) :=
  ∃ s : Nat → Nat, (∀ i j, i < n → j < n → s i = s j → i = j) ∧
    ∀ b : Tape, ∃ r, realizes C r ∧ ∀ i, i < n → (r (s i) ↔ b i = true)

def dimension (C : Test → Prop) :=
  if h : ∃ n, shattered C n ∧ ∀ m, shattered C m → m ≤ n
  then choose h else 0
end
end Census

/- CensusIncidence -/
namespace Census
open Classical
noncomputable section

inductive Axis where
  | point | number | truth | family | element | classOf | member
  | arrow (a b : Axis)
  | series (a : Axis)
deriving DecidableEq

abbrev Element := (A : Type) × A

abbrev Member := (A : Type 1) × A

def Space (M : Type 2) : Axis → Type 2
  | .point => M
  | .number => ULift.{2} Nat
  | .truth => ULift.{2} Prop
  | .family => ULift.{2} Type
  | .element => ULift.{2} Element
  | .classOf => Type 1
  | .member => Member
  | .arrow a b => Space M a → Space M b
  | .series a => List (Space M a)

abbrev Coord (M : Type 2) := (a : Axis) × Space M a

abbrev Column := (M : Type 2) → Tape → List (Coord M) → Prop

def valid (d : Axis) : Column := fun _ _ l => ∃ x r, l = ⟨d,x⟩ :: r

def relation (R : ∀ M, Coord M → Coord M → Prop) : Column :=
  fun M _ l => ∃ x y r, l = x::y::r ∧ R M x y

def ternary (R : ∀ M, Coord M → Coord M → Coord M → Prop) : Column :=
  fun M _ l => ∃ x y z r, l = x::y::z::r ∧ R M x y z

def equation : Column := relation fun _ x y => x = y

def action : Column := ternary fun M x y z =>
  ∃ (a b : Axis) (f : Space M (.arrow a b)) (v : Space M a),
    x = ⟨.arrow a b,f⟩ ∧ y = ⟨a,v⟩ ∧ z = ⟨b,f v⟩

def sign : Column := fun _ _ l => ∃ r, l = ⟨.truth,ULift.up True⟩ :: r

def origin : Column := fun _ _ l => ∃ r, l = ⟨.number,ULift.up 0⟩ :: r

def successor : Column := relation fun _ x y =>
  ∃ n : Nat, x = ⟨.number,ULift.up n⟩ ∧ y = ⟨.number,ULift.up (n+1)⟩

def bitAt : Column := fun _ z l =>
  ∃ i : Nat, ∃ r, l = ⟨.number,ULift.up i⟩::r ∧ z i = true

def baseOf : Column := relation fun _ x y =>
  ∃ t : Element, x = ⟨.element,ULift.up t⟩ ∧ y = ⟨.family,ULift.up t.1⟩

def fiberOf : Column := relation fun _ x y =>
  ∃ t : Member, x = ⟨.member,t⟩ ∧ y = ⟨.classOf,t.1⟩

def emptyList : Column := fun _ _ l => ∃ a r, l = ⟨.series a,[]⟩ :: r

def joins : Column := ternary fun M x y z =>
  ∃ (a : Axis) (v : Space M a) (s : List (Space M a)),
    x = ⟨a,v⟩ ∧ y = ⟨.series a,s⟩ ∧ z = ⟨.series a,v::s⟩

def extra (p : Column) : Column := fun M z l => ∃ x, p M z (x :: l)

def drop (p : Column) : Column := fun M z l => p M z l.tail

def skip (p : Column) : Column := fun M z l =>
  p M z (match l with | [] => [] | h::r => h::r.tail)

def exchange (p : Column) : Column := fun M z l =>
  p M z (match l with | x::y::r => y::x::r | r => r)

def rotate (p : Column) : Column := fun M z l =>
  p M z (match l with | x::y::w::r => y::w::x::r | r => r)
end
end Census

/- CensusPanel -/
namespace Census
open Classical
noncomputable section

def atoms : List Column :=
  [equation,action,sign,origin,successor,bitAt,baseOf,fiberOf,emptyList,joins]

def generators : List Axis :=
  [.point,.number,.truth,.family,.element,.classOf,.member]

def axes : Nat → List Axis
  | 0 => generators
  | k+1 =>
    let d := axes k
    d ++ d.map Axis.series ++ d.flatMap fun a => d.map (Axis.arrow a)

def span (S : Column → Prop) (q : Column) : Prop :=
  ∀ M z l N w t, (∀ p, S p → (p M z l ↔ p N w t)) → (q M z l ↔ q N w t)

def operations : List (Column → Column) := [extra,drop,skip,exchange,rotate]

def generatorsAt (n : Nat) (S : Column → Prop) (p : Column) : Prop :=
  (∃ a, a ∈ axes n ∧ p = valid a) ∨ S p ∨ (∃ f ∈ operations, ∃ q, S q ∧ p = f q)

def algebra : Nat → Column → Prop
  | 0 => span (fun p => p ∈ atoms ∨ ∃ a ∈ generators, p = valid a)
  | k+1 => span (generatorsAt (k+1) (algebra k))

/-- Use one round per possible bit pattern of the initial incidence
and sort indicators, whether or not that pattern is realized. -/
def rounds := 2 ^ (atoms.length + generators.length)

def panel (p : Test) :=
  ∃ q, algebra rounds q ∧ p = fun z => ∃ M : Type 2, q M z []

def capacity := dimension panel
end
end Census

/- ColorSensitivity -/
namespace TreeColors

/-- The shattering dimension of the family of sensitivity sets of
locally constant incidence cuts. -/
noncomputable def ninetyThirdEntry : Nat := Census.capacity
end TreeColors

/- CensusCompact -/
namespace Census
open Classical
noncomputable section

theorem agrees.trim {n k x y} (h : agrees n x y) (w : k ≤ n) : agrees k x y :=
  fun i b => h i (Nat.lt_of_lt_of_le b w)

def uniformOn (p : Test) (n : Nat) (x : Tape) :=
  ∃ k, ∀ y z, agrees n x y → agrees k y z → (p y ↔ p z)

def put (x : Tape) (n : Nat) (a : Bool) : Tape :=
  fun j => if j = n then a else x j

theorem putKeeps (x n a) : agrees n x (put x n a) := by
  intro i b
  exact (ite_eq_right (Nat.ne_of_lt b)).symm

theorem fork {n x p} (h : ∀ a, uniformOn p (n+1) (put x n a)) : uniformOn p n x := by
  obtain ⟨s,l⟩ := h false
  obtain ⟨t,r⟩ := h true
  refine ⟨s+t,fun y z u v => ?_⟩
  have w : agrees (n+1) (put x n (y n)) y := by
    intro i a
    unfold put
    split
    · subst i; rfl
    exact u _ (by omega)
  cases e : y n with
  | false => rw [e] at w; exact l _ _ w (v.trim (Nat.le_add_right _ _))
  | true => rw [e] at w; exact r _ _ w (v.trim (Nat.le_add_left _ _))

def path (p : Test) : Nat → Tape
  | 0 => fun _ => false
  | n+1 => put (path p n) n (if uniformOn p (n+1) (put (path p n) n false) then true else false)

theorem persist {p n} (h : uniformOn p n (path p n)) : uniformOn p 0 (path p 0) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [path] at h
    split at h
    · rename_i a
      exact fork (fun b => by cases b <;> assumption)
    exact False.elim (by contradiction)

theorem kept (p) {i n} (l : i < n) : path p n i = path p (i+1) i := by
  induction l with
  | refl => rfl
  | @step n h ih =>
    rw [path]
    exact ((putKeeps (path p n) n _ i h).symm).trans ih

theorem compact {p} (h : localTest p) : ∃ k, ∀ y z, agrees k y z → (p y ↔ p z) := by
  let w := fun i => path p (i+1) i
  obtain ⟨n,t⟩ := h w
  have a : uniformOn p n (path p n) := by
    refine ⟨n,fun y z b c => ?_⟩
    have d : agrees n w y := fun i l => (kept p l).symm.trans (b i l)
    exact (t y d).symm.trans (t z (fun i l => (d i l).trans (c i l)))
  obtain ⟨k,q⟩ := persist a
  exact ⟨k,fun y z l => q y z (fun _ e => False.elim (Nat.not_lt_zero _ e)) l⟩
end
end Census

/- CensusFinite -/
namespace Census
open Classical
noncomputable section

def covered (C : Test → Prop) := ∃ l : List Test, ∀ p, C p → p ∈ l

theorem finiteReach (l : List Test) :
    ∃ n, ∀ p ∈ l, localTest p → ∀ z i, n ≤ i → ¬ labels p z i := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨m,h⟩ := ih
    by_cases u : localTest p
    · obtain ⟨n,t⟩ := compact u
      refine ⟨n+m,?_⟩
      intro q g a z i w
      rcases List.mem_cons.mp g with e | e
      · subst q
        exact fun b => b (t _ _ fun j jn => by
          unfold switchAt
          rw [ite_eq_right (by omega : ¬ i = j)])
      exact h q e a _ _ (by omega)
    exact ⟨m,fun q g a => h q ((List.mem_cons.mp g).resolve_left fun e => u (e ▸ a)) a⟩

theorem sampleBound {C} (f : covered C) : ∃ k, ∀ n, shattered C n → n ≤ k := by
  obtain ⟨l,h⟩ := f
  obtain ⟨k,w⟩ := finiteReach l
  refine ⟨k,?_⟩
  rintro n ⟨s,u,v⟩
  obtain ⟨r,⟨p,z,c,q,t⟩,a⟩ := v (fun _ => true)
  have b (i) (e : i < n) : s i < k := by
    apply Nat.lt_of_not_ge
    intro j
    exact w p (h p c) q z _ j ((t _).mp ((a i e).mpr rfl))
  have nodup : ((List.range n).map s).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp_of_mem
      fun x y d g => d (u _ _ (List.mem_range.mp x) (List.mem_range.mp y) g)
  have sub : (List.range n).map s ⊆ List.range k := by
    intro y e
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (b i (List.mem_range.mp t))
  simpa only [List.length_map,List.length_range] using nodup.length_le_of_subset sub

theorem attained {C n} (c : covered C) (p : shattered C n) :
    shattered C (dimension C) ∧ ∀ m, shattered C m → m ≤ dimension C := by
  obtain ⟨k,q⟩ := sampleBound c
  have h : ∃ i, shattered C i ∧ ∀ m, shattered C m → m ≤ i := by
    clear c
    induction k with
    | zero => exact ⟨n,p,fun m a => Nat.le_trans (q m a) (Nat.zero_le _)⟩
    | succ k ih =>
      by_cases s : shattered C (k+1)
      · exact ⟨_,s,q⟩
      apply ih
      intro i a
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (q i a) (fun e => s (e ▸ a : shattered C k.succ)))
  rw [dimension,dite_eq_left h]
  exact choose_spec h
end
end Census

/- CensusSampleProof -/
namespace Census
open Classical
noncomputable section

def paired (n : Nat) (z : Tape) :=
  ∃ i, i < n ∧ z (2*i) = true ∧ z (2*i+1) = true

theorem localPair (n) : localTest (paired n) := by
  intro z
  refine ⟨2*n,?_⟩
  intro w e
  have e1 (i) (b : i < n) := e (2*i) (by omega)
  have e2 (i) (b : i < n) := e (2*i+1) (by omega)
  constructor
  · rintro ⟨i,l,a,b⟩
    exact ⟨i,l,(e1 i l).symm.trans a,(e2 i l).symm.trans b⟩
  rintro ⟨i,l,a,b⟩
  exact ⟨i,l,(e1 i l).trans a,(e2 i l).trans b⟩

def interleave (b : Tape) (i : Nat) := if i % 2 = 0 then false else b (i/2)

theorem evenBit (b i) : interleave b (2*i) = false := by
  rw [interleave,ite_eq_left (by omega)]

theorem oddBit (b i) : interleave b (2*i+1) = b i := by
  rw [interleave,ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

theorem pairRead (b i n) (l : i < n) :
    labels (paired n) (interleave b) (2*i) ↔ b i = true := by
  have no : ¬ paired n (interleave b) := by
    rintro ⟨j,_,h,_⟩
    rw [evenBit] at h
    contradiction
  have r : paired n (switchAt (interleave b) (2*i)) ↔ b i = true := by
    constructor
    · rintro ⟨j,_,a,t⟩
      by_cases h : i = j
      · subst j
        rw [switchAt,ite_eq_right (by omega),oddBit] at t
        exact t
      rw [switchAt,ite_eq_right (by omega),evenBit] at a
      contradiction
    intro e
    refine ⟨i,l,?_,?_⟩
    · rw [switchAt,ite_eq_left rfl,evenBit]
      rfl
    rw [switchAt,ite_eq_right (by omega),oddBit,e]
  simp only [labels,no,r,iff_false,not_not]

theorem completeSample {C n} (h : C (paired n)) : shattered C n := by
  refine ⟨fun i => 2*i,fun i j _ _ e => by dsimp only at e; omega,?_⟩
  intro b
  exact ⟨labels (paired n) (interleave b),
    ⟨paired n,interleave b,h,localPair n,fun _ => Iff.rfl⟩,fun i l => pairRead b i n l⟩

theorem dimensionAtLeast {C n} (c : covered C) (h : C (paired n)) : n ≤ dimension C :=
  (attained c (completeSample h)).2 _ (completeSample h)
end
end Census

/- CensusCover -/
namespace Census
open Classical
noncomputable section
universe u

def picks {α : Type u} : List α → List (List α)
  | [] => [[]]
  | x :: l => picks l ++ (picks l).map (x :: ·)

theorem selected {α : Type u} (p : α → Bool) (l : List α) : l.filter p ∈ picks l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons x l ih =>
    rw [List.filter_cons,picks]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    exact List.mem_append_left _ ih

def finiteColumns (S : Column → Prop) := ∃ l : List Column, ∀ p, S p → p ∈ l

def cell (l : List Column) (M z t) := l.filter fun p => decide (p M z t)

def observe (l : List Column) (u : List (List Column)) : Column :=
  fun M z t => cell l M z t ∈ u

theorem insideCell {p l M z t} (e : p ∈ l) : p ∈ cell l M z t ↔ p M z t := by
  simp only [cell,List.mem_filter,e,true_and,decide_eq_true_eq]

theorem spanFinite {S} (s : finiteColumns S) : finiteColumns (span S) := by
  obtain ⟨l,m⟩ := s
  refine ⟨(picks (picks l)).map (observe l),?_⟩
  intro q h
  let ok (x : List Column) := decide (∃ M z t, cell l M z t = x ∧ q M z t)
  refine List.mem_map.mpr ⟨_,selected ok (picks l),?_⟩
  funext M z t
  apply propext
  rw [observe,List.mem_filter]
  constructor
  · rintro ⟨_,a⟩
    obtain ⟨N,w,b,r,k⟩ := of_decide_eq_true a
    apply (h _ _ _ _ _ _ ?_).mp k
    intro p y
    rw [← insideCell (M:=N) (z:=w) (t:=b) (m p y),r]
    exact insideCell (m p y)
  intro a
  exact ⟨selected _ _,decide_eq_true ⟨M,z,t,rfl,a⟩⟩

theorem finiteEvery (d : Nat) : finiteColumns (algebra d) := by
  induction d with
  | zero =>
    apply spanFinite
    refine ⟨atoms ++ generators.map valid,?_⟩
    rintro p (h | ⟨a,u,rfl⟩)
    · exact List.mem_append_left _ h
    exact List.mem_append_right _ (List.mem_map_of_mem u)
  | succ k ih =>
    obtain ⟨l,c⟩ := ih
    apply spanFinite
    refine ⟨((axes (k+1)).map valid ++ l) ++ operations.flatMap l.map,?_⟩
    rintro p (⟨a,u,rfl⟩ | h | ⟨f,t,q,b,rfl⟩)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem u))
    · exact List.mem_append_left _ (List.mem_append_right _ (c p h))
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,t,List.mem_map_of_mem (c q b)⟩)

theorem finitePanel : covered panel := by
  obtain ⟨l,c⟩ := finiteEvery rounds
  refine ⟨l.map (fun q z => ∃ M, q M z []),?_⟩
  rintro p ⟨q,u,rfl⟩
  exact List.mem_map_of_mem (c q u)
end
end Census

/- CensusMoves -/
namespace Census
open Classical
noncomputable section

theorem sat {S p} (h : S p) : span S p :=
  fun _ _ _ _ _ _ b => b p h

theorem substantial {p d} (h : algebra d p) : algebra (d+1) p :=
  sat (S:=generatorsAt (d+1) (algebra d)) (Or.inr (Or.inl h))

theorem climb {m n p} (h : algebra m p) (l : m ≤ n) : algebra n p := by
  induction l with
  | refl => exact h
  | step _ ih => exact substantial ih

def subbase : Nat → Column → Prop
  | 0 => fun p => p ∈ atoms ∨ ∃ a ∈ generators, p = valid a
  | n+1 => generatorsAt (n+1) (algebra n)

theorem closed (k : Nat) : algebra k = span (subbase k) := by cases k <;> rfl

theorem free {p} (h : p ∈ atoms) : algebra 0 p :=
  sat (S:=subbase 0) (.inl h)

theorem ground {a n} (w : a ∈ axes n) : algebra n (valid a) := by
  rw [closed]
  apply sat
  cases n with
  | zero => exact .inr ⟨a,w,rfl⟩
  | succ k => exact .inl ⟨a,w,rfl⟩

theorem shift {p f d} (h : algebra d p) (w : f ∈ operations) : algebra (d+1) (f p) :=
  sat (S:=generatorsAt _ _) (.inr (.inr ⟨f,w,p,h,rfl⟩))

def both (p q : Column) : Column := fun M z l => p M z l ∧ q M z l

def opposite (p : Column) : Column := fun M z l => ¬ p M z l

theorem negate {p d} (a : algebra d p) : algebra d (opposite p) := by
  rw [closed] at a ⊢
  exact fun _ _ _ _ _ _ e => not_congr (a _ _ _ _ _ _ e)
end
end Census

/- CensusCharts -/
namespace Census
noncomputable section
universe u v w

abbrev Sorts.{a} := Type 2 → Sort a

abbrev constant (α : Sort u) : Sorts.{u} := fun _ => α

abbrev arrows (F : Sorts.{u}) (G : Sorts.{v}) := fun M => F M → G M

abbrev points := fun M : Type 2 => M

abbrev series (F : Type 2 → Type u) := fun M => List (F M)

class Chart (F : Sorts.{u}) where
  axis : Axis
  en : ∀ M, F M → Space M axis
  de : ∀ M, Space M axis → F M
  read : ∀ M x, de M (en M x) = x
  fill : ∀ M x, en M (de M x) = x

abbrev axisOf (F : Sorts.{u}) [Chart F] := Chart.axis (F:=F)

def putAt {F : Sorts.{u}} [Chart F] (M : Type 2) (x : F M) : Coord M :=
  ⟨axisOf F,Chart.en M x⟩

instance : Chart points := ⟨.point,fun _ => id,fun _ => id,fun _ _ => rfl,fun _ _ => rfl⟩

instance : Chart (constant Nat) := ⟨.number,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Chart (constant Prop) := ⟨.truth,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Chart (constant Type) := ⟨.family,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Chart (constant Element) := ⟨.element,fun _ => ULift.up,fun _ => ULift.down,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Chart (constant (Type 1)) := ⟨.classOf,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance : Chart (constant Member) := ⟨.member,fun _ => id,fun _ => id,
  fun _ _ => rfl,fun _ _ => rfl⟩

instance arrowChart (F : Sorts.{u}) (G : Sorts.{v}) [Chart F] [Chart G] :
    Chart (arrows F G) where
  axis := .arrow (axisOf F) (axisOf G)
  en M f x := Chart.en M (f (Chart.de M x))
  de M f x := Chart.de M (f (Chart.en M x))
  read M f := by
    funext x
    simp only [Chart.read]
  fill M f := by
    funext x
    simp only [Chart.fill]

instance seriesChart (F : Type 2 → Type u) [Chart F] : Chart (series F) where
  axis := .series (axisOf F)
  en M := List.map (Chart.en M)
  de M := List.map (Chart.de M)
  read M l := by
    simp only [List.map_map]
    induction l <;> simp_all [Chart.read]
  fill M l := by
    change List (Space M (axisOf F)) at l
    simp only [List.map_map]
    induction l <;> simp_all [Chart.fill] <;> rfl
variable {F : Sorts.{u}} {G : Sorts.{v}} [Chart F] [Chart G] {M : Type 2}

theorem uniqueCoord {x y : F M} :
    putAt (F:=F) M x = putAt (F:=F) M y ↔ x = y := by
  constructor
  · intro e
    have p : Chart.en M x = Chart.en M y := eq_of_heq (Sigma.mk.inj e).2
    rw [← Chart.read M x,← Chart.read M y,p]
  exact fun e => congrArg (putAt (F:=F) M) e

theorem covers (F : Sorts.{u}) [Chart F] (z : Tape) (x : Coord M) (l) :
    valid (axisOf F) M z (x :: l) ↔ ∃ v : F M, x = putAt (F:=F) M v := by
  constructor
  · rintro ⟨w,r,e⟩
    refine ⟨Chart.de M w,?_⟩
    rw [putAt,Chart.fill]
    exact (List.cons.inj e).1
  rintro ⟨v,rfl⟩
  exact ⟨_,_,rfl⟩

theorem applied (f : F M → G M) (x : F M) (y : Coord M) (z l) :
    action M z (putAt (F:=arrows F G) M f :: putAt (F:=F) M x :: y :: l) ↔
    y = putAt (F:=G) M (f x) := by
  let v := Chart.en M x
  let g : Space M (.arrow (axisOf F) (axisOf G)) := Chart.en (F:=arrows F G) M f
  have r : g v = Chart.en M (f x) := by
    change Chart.en M (f (Chart.de M (Chart.en M x))) = _
    rw [Chart.read]
  constructor
  · rintro ⟨_,_,_,_,c,a,b,h,w,t,u,j⟩
    obtain ⟨eq1,c⟩ := List.cons.inj c
    obtain ⟨eq2,c⟩ := List.cons.inj c
    have eq3 := (List.cons.inj c).1
    have d := Sigma.mk.inj (eq1.trans t)
    have e : Axis.arrow (axisOf F) (axisOf G) = Axis.arrow a b := d.1
    obtain ⟨rfl,rfl⟩ := Axis.arrow.inj e
    have m : g = h := eq_of_heq d.2
    have n : v = w := eq_of_heq (Sigma.mk.inj (eq2.trans u)).2
    subst h w
    exact (eq3.trans j).trans (congrArg (Sigma.mk _) r)
  rintro rfl
  exact ⟨_,_,_,_,rfl,_,_,g,v,rfl,rfl,congrArg (Sigma.mk _) r.symm⟩
end
end Census

/- CensusEnv -/
namespace Census
open Classical
noncomputable section
universe u v w

structure Env (I : Sorts.{u}) where
  tape : ∀ M, I M → Tape
  line : ∀ M, I M → List (Coord M)

def empty : Env (constant Tape) := ⟨fun _ => id,fun _ _ => []⟩

abbrev more (I : Sorts.{u}) (F : Sorts.{v}) := fun M => PProd (I M) (F M)
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k : Nat} {e : Env I}

def Env.with (e : Env I) (F : Sorts.{v}) [Chart F] : Env (more I F) :=
  ⟨fun M i => e.tape M i.1,fun M i => putAt (F:=F) M i.2 :: e.line M i.1⟩

def Screen (e : Env I) (p : ∀ M, I M → Prop) (n : Nat) :=
  ∃ q, algebra n q ∧ ∀ M i, q M (e.tape M i) (e.line M i) ↔ p M i

def Domain (F : Sorts.{v}) [Chart F] (n : Nat) := axisOf F ∈ axes n

def Visible (e : Env I) {F : Sorts.{v}} [Chart F] (a : ∀ M, I M → F M) (n : Nat) :=
  ∃ q, algebra n q ∧ ∀ M i y, q M (e.tape M i) (y :: e.line M i) ↔ y = putAt (F:=F) M (a M i)

theorem Domain.raise (h : Domain F n) (l : n ≤ k) : Domain F k := by
  induction l with
  | refl => exact h
  | step _ ih => exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem Domain.arrow (f : Domain F n) (g : Domain G k) :
    Domain (arrows F G) (max n k + 1) :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,f.raise (Nat.le_max_left _ _),List.mem_map_of_mem (g.raise (Nat.le_max_right _ _))⟩)

theorem Domain.list {H : Type 2 → Type v} [Chart H] (f : Domain H n) :
    Domain (series H) (n+1) :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem f))

theorem Domain.num : Domain (constant Nat) 0 := by unfold Domain; decide

theorem Domain.truth : Domain (constant Prop) 0 := by unfold Domain; decide

theorem Domain.obj : Domain points 0 := by unfold Domain; decide

theorem Domain.fam : Domain (constant Type) 0 := by unfold Domain; decide

theorem Domain.element : Domain (constant Element) 0 := by unfold Domain; decide

theorem Domain.index : Domain (constant (Type 1)) 0 := by unfold Domain; decide

theorem Domain.member : Domain (constant Member) 0 := by unfold Domain; decide

theorem comb {p q} (a : algebra n p) (b : algebra k q) :
    algebra (max n k) (both p q) := by
  have g := climb a (Nat.le_max_left n k)
  have h := climb b (Nat.le_max_right n k)
  rw [closed] at g h ⊢
  exact fun _ _ _ _ _ _ b => and_congr (g _ _ _ _ _ _ b) (h _ _ _ _ _ _ b)

theorem wk {p} (a : algebra n p) : algebra (n+1) (drop p) :=
  shift a (by simp [operations])

theorem wkAt {p} (a : algebra n p) : algebra (n+1) (skip p) :=
  shift a (by simp [operations])

theorem swap {p} (a : algebra n p) : algebra (n+1) (exchange p) :=
  shift a (by simp [operations])

theorem roll {p} (a : algebra n p) : algebra (n+1) (rotate p) :=
  shift a (by simp [operations])

theorem project {p} (a : algebra n p) : algebra (n+1) (extra p) :=
  shift a (by simp [operations])
variable {p r : ∀ M, I M → Prop} {a b : ∀ M, I M → F M}

theorem Screen.neg (s : Screen e p n) : Screen e (fun M i => ¬p M i) n := by
  obtain ⟨q,t,h⟩ := s
  exact ⟨_,negate t,fun M i => not_congr (h M i)⟩

theorem Screen.and (s : Screen e p n) (t : Screen e r k) :
    Screen e (fun M i => p M i ∧ r M i) (max n k) := by
  obtain ⟨_,q,f⟩ := s
  obtain ⟨_,u,g⟩ := t
  exact ⟨_,comb q u,fun M i => and_congr (f M i) (g M i)⟩

theorem Screen.grow (s : Screen e p n) (h : n ≤ k) : Screen e p k := by
  obtain ⟨_,t,u⟩ := s
  exact ⟨_,climb t h,u⟩

theorem Visible.grow (s : Visible (F:=F) e a n) (h : n ≤ k) : Visible (F:=F) e a k := by
  obtain ⟨_,t,u⟩ := s
  exact ⟨_,climb t h,u⟩

theorem Screen.under (s : Screen e p n) (_a : Domain F k) :
    Screen (e.with F) (fun M j => p M j.1) (n+1) := by
  obtain ⟨_,h,t⟩ := s
  exact ⟨_,wk h,fun M i => t M i.1⟩

theorem Visible.under (s : Visible (F:=F) e a n) (_b : Domain G k) :
    Visible (F:=F) (e.with G) (fun M j => a M j.1) (n+1) := by
  obtain ⟨_,h,t⟩ := s
  exact ⟨_,wkAt h,fun M i y => t M i.1 y⟩

theorem Domain.last (_h : Domain F k) (e : Env I) :
    Visible (F:=F) (e.with F) (fun _ i => i.2) 0 := by
  refine ⟨equation,free List.mem_cons_self,?_⟩
  intro M i x
  change (∃ _ _ _, x :: putAt (F:=F) M i.2 :: e.line M i.1 = _ ∧ _) ↔ _
  simp [eq_comm]

theorem Visible.is (s : Visible (F:=F) e a n) (t : Visible (F:=F) e b k) :
    Screen e (fun M i => a M i = b M i) (max n k + 1) := by
  obtain ⟨x,g,f⟩ := s
  obtain ⟨y,h,q⟩ := t
  refine ⟨_,project (comb g h),?_⟩
  intro M i
  simp only [extra,both,f,q,exists_eq_left,uniqueCoord]
end
end Census

/- CensusAbstract -/
namespace Census
open Classical
noncomputable section
universe u v w
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k r : Nat} {e : Env I}

theorem Visible.ap {f : ∀ M, I M → F M → G M} {x : ∀ M, I M → F M}
    (s : Visible (F:=arrows F G) e f n) (t : Visible (F:=F) e x k) :
    Visible (F:=G) e (fun M i => f M i (x M i)) (max n k + 4) := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨d,h,w⟩ := t
  have g : algebra 0 action := free (by simp [atoms])
  refine ⟨_,climb (project (project
    (comb (wkAt (wkAt b)) (comb (wk (wkAt h)) g)))) (by omega),?_⟩
  intro M i z
  change (∃ y v, a M (e.tape M i) (v::e.line M i) ∧
    d M (e.tape M i) (y::e.line M i) ∧ action M (e.tape M i) (v::y::z::e.line M i)) ↔ _
  simp only [c,w,exists_eq_left]
  exact applied (F:=F) (G:=G) _ _ _ _ _

theorem Domain.any {p : ∀ M, more I F M → Prop} (w : Domain F k)
    (s : Screen (e.with F) p n) :
    Screen e (fun M i => ∃ x : F M, p M ⟨i,x⟩) (max k n + 1) := by
  obtain ⟨q,a,t⟩ := s
  refine ⟨_,project (comb (ground w) a),?_⟩
  intro M i
  constructor
  · rintro ⟨x,g,h⟩
    obtain ⟨y,rfl⟩ := (covers F _ _ _).mp g
    exact ⟨y,(t M ⟨i,y⟩).mp h⟩
  rintro ⟨y,h⟩
  exact ⟨_,(covers F _ _ _).mpr ⟨y,rfl⟩,(t M ⟨i,y⟩).mpr h⟩

theorem Domain.all {p : ∀ M, more I F M → Prop} (w : Domain F k)
    (s : Screen (e.with F) p n) :
    Screen e (fun M i => ∀ x : F M, p M ⟨i,x⟩) (max k n + 1) := by
  simpa only [not_exists,not_not] using (w.any s.neg).neg

theorem Domain.solves {p : ∀ M, more I F M → Prop} {a : ∀ M, I M → F M}
    (w : Domain F k) (h : Screen (e.with F) p n)
    (r : ∀ M i y, p M ⟨i,y⟩ ↔ a M i = y) : Visible (F:=F) e a (max k n) := by
  obtain ⟨q,b,t⟩ := h
  refine ⟨_,comb (ground w) b,?_⟩
  intro M i j
  constructor
  · rintro ⟨u,d⟩
    obtain ⟨y,rfl⟩ := (covers F _ _ _).mp u
    exact uniqueCoord.mpr ((r M i y).mp ((t M ⟨i,y⟩).mp d)).symm
  rintro rfl
  exact ⟨(covers F _ _ _).mpr ⟨_,rfl⟩,(t M ⟨_,_⟩).mpr ((r M _ _).mpr rfl)⟩

theorem Domain.abstract {g : ∀ M, more I F M → G M} (a : Domain F k) (b : Domain G r)
    (s : Visible (F:=G) (e.with F) g n) :
    Visible (F:=arrows F G) e (fun M i x => g M ⟨i,x⟩) (max (max k r) n + 5) := by
  obtain ⟨q,t,h⟩ := s
  have ac : algebra 0 action := free (by simp [atoms])
  have job := project (comb (roll (swap ac)) (roll (roll (wk t))))
  have nor := negate (project (comb (ground a) (negate job)))
  refine ⟨_,climb (comb (ground (a.arrow b)) nor) (by omega),?_⟩
  intro M i y
  let f := fun x : F M => g M ⟨i,x⟩
  have key (j : F M → G M) :
      opposite (extra (both (valid (axisOf F))
        (opposite (extra (both (rotate (exchange action)) (rotate (rotate (drop q))))))))
        M (e.tape M i) (putAt (F:=arrows F G) M j :: e.line M i) ↔ j = f := by
    constructor
    · intro l
      funext x
      apply Classical.byContradiction
      intro neq
      apply l
      refine ⟨_,(covers F _ _ _).mpr ⟨x,rfl⟩,?_⟩
      rintro ⟨v,u,p⟩
      have z := (applied (F:=F) (G:=G) j x v (e.tape M i) (e.line M i)).mp u
      exact neq (uniqueCoord.mp (z.symm.trans ((h M ⟨i,x⟩ v).mp p)))
    rintro rfl ⟨v,u,p⟩
    obtain ⟨x,rfl⟩ := (covers F _ _ _).mp u
    exact p ⟨_,(applied (F:=F) (G:=G) f x _ (e.tape M i) (e.line M i)).mpr rfl,
      (h M ⟨i,x⟩ _).mpr rfl⟩
  constructor
  · rintro ⟨u,l⟩
    obtain ⟨j,rfl⟩ := (covers (arrows F G) _ _ _).mp u
    exact uniqueCoord.mpr ((key j).mp l)
  rintro rfl
  exact ⟨(covers _ _ _ _).mpr ⟨f,rfl⟩,(key f).mpr rfl⟩
end
end Census

/- CensusLogic -/
namespace Census
open Classical
noncomputable section
universe u v w
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k r : Nat} {e : Env I}
variable {p q : ∀ M, I M → Prop}

abbrev Viewed (e : Env I) (p : ∀ M, I M → Prop) (d : Nat) :=
  Visible (F:=constant Prop) e p d

theorem Screen.congr (a : Screen e p n) (w : ∀ M i, p M i ↔ q M i) : Screen e q n := by
  obtain ⟨t,d,j⟩ := a
  exact ⟨_,d,fun M i => (j M i).trans (w M i)⟩

theorem Visible.congr {x y : ∀ M, I M → F M} (a : Visible (F:=F) e x n)
    (w : ∀ M i, x M i = y M i) : Visible (F:=F) e y n := by
  rw [← funext fun M => funext (w M)]
  exact a

theorem Screen.imp (a : Screen e p n) (b : Screen e q k) :
    Screen e (fun M i => p M i → q M i) (max n k) :=
  (a.and b.neg).neg.congr fun _ _ => by simp

theorem Screen.iff (a : Screen e p n) (b : Screen e q k) :
    Screen e (fun M i => p M i ↔ q M i) (max n k) := by
  have l := (a.imp b).and (b.imp a)
  rw [Nat.max_comm k n,Nat.max_self] at l
  exact l.congr fun _ _ => iff_iff_implies_and_implies.symm

theorem readsSign (M p z l) :
    sign M z (putAt (F:=constant Prop) M p :: l) ↔ p := by
  change (∃ r, putAt (F:=constant Prop) M p :: l =
    putAt (F:=constant Prop) M True :: r) ↔ p
  simp [uniqueCoord]

theorem Screen.view (a : Screen e p n) : Viewed e p (n+1) := by
  have act : Screen (e.with (constant Prop)) (fun _ i => i.2) 0 :=
    ⟨_,free (p:=sign) (by simp [atoms]),fun _ _ => readsSign _ _ _ _⟩
  have t := Domain.truth.solves (a:=p) ((a.under Domain.truth).iff act)
    (fun _ _ _ => ⟨propext,fun h => h ▸ Iff.rfl⟩)
  exact t.grow (by omega)

theorem Visible.screen (a : Viewed e p n) : Screen e p (n+1) := by
  obtain ⟨t,h,v⟩ := a
  have act : algebra 0 sign := free (by simp [atoms])
  refine ⟨_,climb (project (comb h act)) (by omega),?_⟩
  intro M i
  simp only [extra,both,v,exists_eq_left,readsSign]

theorem Domain.solve {g : ∀ M, more I F M → Prop} {a : ∀ M, I M → F M}
    (w : Domain F k) (h : Viewed (e.with F) g n)
    (r : ∀ M i y, g M ⟨i,y⟩ ↔ a M i = y) :
    Visible (F:=F) e a (max k (n+1)) :=
  w.solves h.screen r

theorem Domain.every {g : ∀ M, more I F M → Prop} (w : Domain F k)
    (h : Viewed (e.with F) g n) :
    Viewed e (fun M i => ∀ x : F M, g M ⟨i,x⟩) (max k (n+1)+2) :=
  (w.all h.screen).view

theorem Domain.some {g : ∀ M, more I F M → Prop} (w : Domain F k)
    (h : Viewed (e.with F) g n) :
    Viewed e (fun M i => ∃ x : F M, g M ⟨i,x⟩) (max k (n+1)+2) :=
  (w.any h.screen).view

theorem Visible.test {x y : ∀ M, I M → F M} (a : Visible (F:=F) e x n)
    (b : Visible (F:=F) e y k) : Viewed e (fun M i => x M i = y M i) (max n k+2) :=
  (a.is b).view

theorem Visible.neg (a : Viewed e p n) : Viewed e (fun M i => ¬p M i) (n+2) :=
  a.screen.neg.view

theorem Visible.and (a : Viewed e p n) (b : Viewed e q k) :
    Viewed e (fun M i => p M i ∧ q M i) (max (n+1) (k+1) + 1) :=
  (a.screen.and b.screen).view

theorem Visible.imp (a : Viewed e p n) (b : Viewed e q k) :
    Viewed e (fun M i => p M i → q M i) (max (n+1) (k+1) + 1) :=
  (a.screen.imp b.screen).view

theorem Visible.iff (a : Viewed e p n) (b : Viewed e q k) :
    Viewed e (fun M i => p M i ↔ q M i) (max (n+1) (k+1) + 1) :=
  (a.screen.iff b.screen).view
end
end Census

/- CensusAtom -/
namespace Census
open Classical
noncomputable section
universe u v w
variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k r : Nat} {e : Env I}

theorem Visible.ite {p : ∀ M, I M → Prop} [∀ M i, Decidable (p M i)]
    {x y : ∀ M, I M → F M}
    (a : Viewed e p n) (b : Visible (F:=F) e x k) (c : Visible (F:=F) e y r) :
    Visible (F:=F) e (fun M i => if p M i then x M i else y M i) (max (n+2) (max k r)) := by
  obtain ⟨q,t,h⟩ := a.screen
  obtain ⟨_,u,l⟩ := b
  obtain ⟨_,v,j⟩ := c
  have g := negate (comb (negate (comb (wk t) u)) (negate (comb (negate (wk t)) v)))
  refine ⟨_,climb g (by omega),?_⟩
  intro M i z
  change (¬ (¬ (q M (e.tape M i) (e.line M i) ∧ _) ∧ ¬(¬q M (e.tape M i) (e.line M i) ∧ _))) ↔ _
  by_cases s : p M i <;> simp [h,s,l,j]

theorem Visible.zero (e : Env I) :
    Visible (F:=constant Nat) e (fun _ _ => 0) 0 := by
  refine ⟨origin,free (by simp [atoms]),?_⟩
  intro M i y
  change (∃ r, y :: e.line M i = putAt (F:=constant Nat) M 0 :: r) ↔ _
  simp

theorem Visible.via {x : ∀ M, I M → F M} {c : Column} {f : ∀ M, F M → G M}
    (b : Visible (F:=F) e x n) (a : algebra 0 c)
    (w : ∀ M y z t l, c M t (putAt (F:=F) M y :: z :: l) ↔ z = putAt (F:=G) M (f M y)) :
    Visible (F:=G) e (fun M i => f M (x M i)) (n+2) := by
  obtain ⟨q,m,p⟩ := b
  refine ⟨_,climb (project (comb (wkAt m) a)) (by omega),?_⟩
  intro M i z
  change (∃ y, q M (e.tape M i) (y :: e.line M i) ∧
    c M (e.tape M i) (y :: z :: e.line M i)) ↔ _
  simp only [p,exists_eq_left,w]

theorem Visible.succ {x} (s : Visible (F:=constant Nat) e x n) :
    Visible (F:=constant Nat) e (fun M i => (x M i).succ) (n+2) := by
  apply s.via (f:=fun _ => Nat.succ) (c:=successor) (free (by simp [atoms]))
  intro M y z t l
  change (∃ a b r, _ = a::b::r ∧ ∃ i, a = putAt (F:=constant Nat) M i ∧
    b = putAt (F:=constant Nat) M (i+1)) ↔ _
  simp [and_assoc,uniqueCoord]

theorem Visible.nat (m : Nat) (e : Env I) :
    Visible (F:=constant Nat) e (fun _ _ => m) (2*m) := by
  induction m with
  | zero => exact .zero _
  | succ m ih => rw [Nat.mul_succ]; exact ih.succ

theorem Visible.bit {x} (s : Visible (F:=constant Nat) e x n) :
    Viewed e (fun M i => e.tape M i (x M i) = true) (n+2) := by
  obtain ⟨q,u,h⟩ := s
  have act : algebra 0 bitAt := free (by simp [atoms])
  apply Screen.view
  refine ⟨_,climb (project (comb u act)) (by omega),?_⟩
  intro M i
  have eq (n) : bitAt M (e.tape M i) (putAt (F:=constant Nat) M n :: e.line M i) ↔
      e.tape M i n = true := by
    change (∃ a r, _ = putAt (F:=constant Nat) M a :: r ∧ _) ↔ _
    simp [uniqueCoord]
  simp only [extra,both,h,exists_eq_left,eq]

theorem Visible.base {x} (s : Visible (F:=constant Element) e x n) :
    Visible (F:=constant Type) e (fun M i => (x M i).1) (n+2) := by
  apply s.via (f:=fun _ y => y.1) (c:=baseOf) (free (by simp [atoms]))
  intro M y z t l
  change (∃ a b r, _ = a::b::r ∧ ∃ i, a = putAt (F:=constant Element) M i ∧
    b = putAt (F:=constant Type) M i.1) ↔ _
  simp [and_assoc,uniqueCoord]

theorem Visible.fiber {x} (s : Visible (F:=constant Member) e x n) :
    Visible (F:=constant (Type 1)) e (fun M i => (x M i).1) (n+2) := by
  apply s.via (f:=fun _ y => y.1) (c:=fiberOf) (free (by simp [atoms]))
  intro M y z t l
  change (∃ a b r, _ = a::b::r ∧ ∃ i, a = putAt (F:=constant Member) M i ∧
    b = putAt (F:=constant (Type 1)) M i.1) ↔ _
  simp [and_assoc,uniqueCoord]
end
end Census

/- CensusLists -/
namespace Census
open Classical
noncomputable section
universe u v
variable {I : Sorts.{u}} {F : Type 2 → Type v} [Chart F]
variable {n k : Nat} {e : Env I}

theorem Visible.nil (h : Domain F n) (e : Env I) :
    Visible (F:=series F) e (fun _ _ => []) (n+1) := by
  have a : algebra 0 emptyList := free (by simp [atoms])
  refine ⟨_,climb (comb (ground h.list) a) (by omega),?_⟩
  intro M i y
  constructor
  · rintro ⟨u,b,t,w⟩
    have eq := (List.cons.inj w).1
    obtain ⟨x,rfl⟩ := (covers _ _ _ _).mp u
    have r : Axis.series (axisOf F) = Axis.series b := (Sigma.mk.inj eq).1
    obtain rfl := Axis.series.inj r
    exact eq
  rintro rfl
  exact ⟨(covers _ _ _ _).mpr ⟨[],rfl⟩,_,_,rfl⟩

theorem joined {M} (x : F M) (s : List (F M)) (z : Coord M) (t l) :
    joins M t (putAt (F:=F) M x :: putAt (F:=series F) M s :: z :: l) ↔
    z = putAt (F:=series F) M (x::s) := by
  constructor
  · rintro ⟨_,_,_,_,w,a,v,u,f,g,h⟩
    obtain ⟨p,w⟩ := List.cons.inj w
    obtain ⟨q,w⟩ := List.cons.inj w
    obtain ⟨b,_⟩ := List.cons.inj w
    obtain rfl := (Sigma.mk.inj (p.trans f)).1
    have e1 : Chart.en M x = v := eq_of_heq (Sigma.mk.inj (p.trans f)).2
    have e2 : List.map (Chart.en M) s = u := eq_of_heq (Sigma.mk.inj (q.trans g)).2
    subst v u
    exact b.trans h
  rintro rfl
  exact ⟨_,_,_,_,rfl,_,_,_,rfl,rfl,rfl⟩

theorem Visible.cons {x : ∀ M, I M → F M} {s : ∀ M, I M → List (F M)}
    (a : Visible (F:=F) e x n) (b : Visible (F:=series F) e s k) :
    Visible (F:=series F) e (fun M i => x M i :: s M i) (max n k + 4) := by
  obtain ⟨f,g,h⟩ := a
  obtain ⟨p,q,r⟩ := b
  have u : algebra 0 joins := free (by simp [atoms])
  refine ⟨_,climb (project (project (comb (wkAt (wkAt g))
    (comb (wk (wkAt q)) u)))) (by omega),?_⟩
  intro M i z
  change (∃ y v, f M (e.tape M i) (v::e.line M i) ∧
    p M (e.tape M i) (y::e.line M i) ∧ joins M (e.tape M i) (v::y::z::e.line M i)) ↔ _
  simp only [h,r,exists_eq_left]
  exact joined _ _ _ _ _
end
end Census

/- EtchingModel -/
namespace Etching
open Classical Census
noncomputable section
variable {M : Type 2}

/-- A range indexed by some member of the middle universe.
The fixed domain of h makes this presentation a simple-type predicate. -/
def narrow (P : M → Prop) :=
  ∃ (I : Type 1) (h : Member → M), ∀ x, P x ↔ ∃ a, a.1 = I ∧ h a = x

theorem rangeCriterion (z : M) (P : M → Prop) :
    narrow P ↔ ∃ (I : Type 1) (f : I → M), ∀ x, P x ↔ ∃ i, f i = x := by
  constructor
  · rintro ⟨I,h,g⟩
    refine ⟨I,fun i => h ⟨I,i⟩,fun x => (g x).trans ?_⟩
    constructor
    · rintro ⟨⟨J,a⟩,e,q⟩
      change J = I at e
      subst J
      exact ⟨a,q⟩
    rintro ⟨i,rfl⟩
    exact ⟨⟨_,i⟩,rfl,rfl⟩
  rintro ⟨I,f,w⟩
  let h (a : Member) := if e : a.1 = I then f (e ▸ a.2) else z
  refine ⟨I,h,fun x => (w x).trans ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨I,i⟩,rfl,by simp [h]⟩
  rintro ⟨⟨J,a⟩,e,rfl⟩
  change J = I at e
  subst J
  exact ⟨a,by simp [h]⟩

theorem image {I : Type 1} (z : M) (f : I → M) : narrow (fun x => ∃ i, f i = x) :=
  (rangeCriterion z _).mpr ⟨I,f,fun _ => Iff.rfl⟩

def grades (d : Nat → M) (t : Type → M) (u : Element → M)
    (p : M → M → M) (b : (M → Prop) → M) :=
  ∃ c : M → Nat, (∀ n, c (d n) = 0) ∧ (∀ A, c (t A) = 1) ∧
    (∀ a, c (u a) = 2) ∧ (∀ x y, c (p x y) = 3) ∧
    (∀ P, narrow P → c (b P) = 4)

def separated (d : Nat → M) (t : Type → M) (u : Element → M)
    (p : M → M → M) (b : (M → Prop) → M) :=
  (∀ x y, d x = d y → x = y) ∧ (∀ x y, t x = t y → x = y) ∧
  (∀ x y, u x = u y → x = y) ∧ (∀ x y a c, p x y = p a c → x = a ∧ y = c) ∧
  (∀ P Q, narrow P → narrow Q → b P = b Q → P = Q) ∧
  (∀ P, ¬narrow P → b P = d 0)

def generated (d : Nat → M) (t : Type → M) (u : Element → M)
    (p : M → M → M) (b : (M → Prop) → M) :=
  ∀ R : M → Prop, (∀ x, R (d x)) → (∀ A, R (t A)) →
    (∀ a, R (u a)) → (∀ x y, R x → R y → R (p x y)) →
    (∀ P, narrow P → (∀ x, P x → R x) → R (b P)) → ∀ x, R x

structure Frame (M : Type 2) where
  dig : Nat → M
  tag : Type → M
  elt : Element → M
  join : M → M → M
  set : (M → Prop) → M

def Fits (s : Frame M) :=
  grades s.dig s.tag s.elt s.join s.set ∧ separated s.dig s.tag s.elt s.join s.set ∧
    generated s.dig s.tag s.elt s.join s.set
open Kinetic

def canonical : Frame Signal :=
  ⟨digit,tag,fun v => token _ v.2,pair,port⟩

def kind : Raw → Nat
  | .digit _ => 0
  | .label _ => 1
  | .token _ _ => 2
  | .joint _ _ => 3
  | .bank _ _ => 4

theorem readKind (x : Raw) : kind (rep (make x)) = kind x := by
  have a : matchRaw (rep (make x)) x := same.mp (showRep _)
  generalize rep (make x) = y at *
  cases y <;> cases x <;> first | rfl | simp only [matchRaw] at a

theorem canonicalGrades : grades digit tag (fun v => token _ v.2) pair port := by
  refine ⟨fun x => kind (rep x),fun _ => readKind _,fun _ => readKind _,
    fun _ => readKind _,fun _ _ => readKind _,?_⟩
  intro P w
  obtain ⟨I,f,r⟩ := (rangeCriterion (digit 0) P).mp w
  rw [portOn r]
  exact readKind _

theorem canonicalSeparation : separated digit tag (fun v => token _ v.2) pair port := by
  refine ⟨fun _ _ h => digitEq.mp h,fun _ _ h => tagEq.mp h,?_,
    fun _ _ _ _ h => pairEq.mp h,?_,?_⟩
  · rintro ⟨A,x⟩ ⟨B,y⟩ h
    have t : A = B ∧ HEq x y := same.mp h
    exact Sigma.ext t.1 t.2
  · intro P Q a c h
    obtain ⟨I,f,e⟩ := (rangeCriterion (digit 0) _).mp a
    obtain ⟨J,g,r⟩ := (rangeCriterion (digit 0) _).mp c
    funext x
    apply propext
    rw [← portHas e,← portHas r,h]
  intro P a
  exact dite_eq_right (mt (rangeCriterion (digit 0) P).mpr a)

theorem canonicalGenerated : generated digit tag (fun v => token _ v.2) pair port := by
  intro R d t u j b s
  rw [← showRep s]
  generalize rep s = x
  induction x with
  | digit n => exact d n
  | label A => exact t A
  | token A x => exact u ⟨A,x⟩
  | joint a c h g =>
    have r : pair (make a) (make c) = make (.joint a c) := by
      apply same.mpr
      exact And.intro (same.mp (showRep _)) (same.mp (showRep _))
    exact r ▸ j _ _ h g
  | bank I f ih =>
    let P (x : Signal) := ∃ i, make (f i) = x
    have w : port P = make (.bank I f) := by
      rw [portOn (f:=fun i => make (f i)) (P:=P) (fun _ => Iff.rfl)]
      apply same.mpr
      constructor
      · exact fun i => ⟨i,same.mp (showRep _)⟩
      exact fun i => ⟨i,same.mp (showRep _)⟩
    rw [← w]
    exact b P (image (digit 0) (fun i => make (f i))) (by rintro _ ⟨i,rfl⟩; exact ih i)

theorem canonicalFits : Fits canonical :=
  ⟨canonicalGrades,canonicalSeparation,canonicalGenerated⟩
end
end Etching

/- EtchingFold -/
namespace Etching
open Classical Census Kinetic
noncomputable section
variable {M : Type 2}

def fold (s : Frame M) : Raw → M
  | .digit n => s.dig n
  | .label A => s.tag A
  | .token A x => s.elt ⟨A,x⟩
  | .joint x y => s.join (fold s x) (fold s y)
  | .bank I f => s.set (fun z => ∃ i : I, fold s (f i) = z)
variable {s : Frame M}

theorem kindRecovered (a : Fits s) : ∃ c : M → Nat, ∀ x, c (fold s x) = kind x := by
  obtain ⟨c,d,t,u,p,b⟩ := a.1
  refine ⟨c,?_⟩
  intro x
  cases x with
  | digit n => exact d n
  | label A => exact t A
  | token A x => exact u ⟨A,x⟩
  | joint x y => exact p _ _
  | bank _ f => exact b _ (image (s.dig 0) (fun i => fold s (f i)))

theorem foldEq (a : Fits s) (x y : Raw) : fold s x = fold s y ↔ matchRaw x y := by
  obtain ⟨c,w⟩ := kindRecovered a
  obtain ⟨d,t,u,p,b,_⟩ := a.2.1
  have tags {i j} (h : fold s i = fold s j) : kind i = kind j :=
    (w i).symm.trans ((congrArg c h).trans (w j))
  induction x generalizing y with
  | digit n =>
    cases y <;> simp only [matchRaw] <;> first
      | exact ⟨d _ _,fun e => by rw [e]⟩
      | exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | label A =>
    cases y <;> simp only [matchRaw] <;> first
      | exact ⟨t _ _,fun e => by rw [e]⟩
      | exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | token A x =>
    cases y with
    | token B y =>
      constructor
      · intro h
        exact Sigma.mk.inj (u ⟨A,x⟩ ⟨B,y⟩ h)
      intro h
      have e : A = B ∧ HEq x y := h
      exact congrArg s.elt (Sigma.ext e.1 e.2)
    | _ => exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | joint x z l r =>
    cases y with
    | joint j k =>
      constructor
      · intro h
        have g := p (fold s x) (fold s z) (fold s j) (fold s k) h
        exact And.intro ((l j).mp g.1) ((r k).mp g.2)
      intro h
      have e : matchRaw x j ∧ matchRaw z k := h
      rw [Etching.fold,Etching.fold,(l j).mpr e.1,(r k).mpr e.2]
    | _ => exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩
  | bank I f h =>
    cases y with
    | bank J g =>
      have i := image (s.dig 0) (fun i => fold s (f i))
      have j := image (s.dig 0) (fun j => fold s (g j))
      rw [matchRaw,fold,fold]
      constructor
      · intro e
        have q := b _ _ i j e
        constructor
        · intro i
          have v : ∃ j, fold s (g j) = fold s (f i) :=
            (congrFun q (fold s (f i))) ▸ (show ∃ i', fold s (f i') = fold s (f i) from ⟨i,rfl⟩)
          obtain ⟨j,t⟩ := v
          exact ⟨j,(h i _).mp t.symm⟩
        intro j
        have v : ∃ i, fold s (f i) = fold s (g j) :=
          (congrFun q.symm (fold s (g j))) ▸ (show ∃ j', fold s (g j') = fold s (g j) from ⟨j,rfl⟩)
        obtain ⟨i,t⟩ := v
        exact ⟨i,(h i _).mp t⟩
      rintro ⟨q,r⟩
      apply congrArg s.set
      funext z
      apply propext
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,e⟩ := q i
        exact ⟨j,((h i _).mpr e).symm⟩
      rintro ⟨j,rfl⟩
      obtain ⟨i,e⟩ := r j
      exact ⟨i,(h i _).mpr e⟩
    | _ => exact ⟨fun e => by have := tags e; simp [kind] at this,False.elim⟩

theorem allFold (a : Fits s) (y : M) : ∃ x, fold s x = y := by
  apply a.2.2 (fun z => ∃ x, fold s x = z) (fun n => ⟨.digit n,rfl⟩)
    (fun A => ⟨.label A,rfl⟩) (fun t => ⟨.token _ t.2,rfl⟩) _ _ y
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨.joint i j,rfl⟩
  intro P h r
  obtain ⟨I,f,b⟩ := (rangeCriterion (s.dig 0) _).mp h
  have w (i : I) := r (f i) ((b _).mpr ⟨i,rfl⟩)
  refine ⟨.bank I (fun i => choose (w i)),?_⟩
  rw [fold]
  apply congrArg s.set
  funext z
  have h (i : I) : fold s (choose (w i)) = f i := choose_spec (w i)
  exact propext (by simp only [b,h])

def showIn (s : Frame M) (x : Signal) := fold s (rep x)

theorem display (a : Fits s) (x : Raw) : showIn s (make x) = fold s x :=
  (foldEq a _ _).mpr (same.mp (showRep _))

theorem bijective (a : Fits s) :
    (∀ x y, showIn s x = showIn s y ↔ x = y) ∧ (∀ z, ∃ x, showIn s x = z) := by
  constructor
  · intro x y
    exact (foldEq a _ _).trans (same.symm.trans (by rw [showRep,showRep]))
  intro z
  obtain ⟨x,rfl⟩ := allFold a z
  exact ⟨_,display a x⟩
end
end Etching

/- EtchingProbes -/
namespace Etching
open Classical Census Kinetic
noncomputable section
variable {M : Type 2}
namespace Frame

def contains (s : Frame M) (x y : M) := ∃ P, narrow P ∧ x = s.set P ∧ P y

def singleOr {A : Type u} (z : A) (P : A → Prop) :=
  if h : ∃ x, P x ∧ ∀ y, P y → x = y then choose h else z

def select (s : Frame M) (P : M → Prop) := singleOr (s.dig 0) P

def count (s : Frame M) (x : M) := singleOr 0 (fun n => s.dig n = x)

def fst (s : Frame M) (w : M) := s.select fun x => ∃ y, w = s.join x y

def snd (s : Frame M) (w : M) := s.select fun y => ∃ x, w = s.join x y

def read (s : Frame M) (w x : M) := s.select fun y => s.contains w (s.join x y)

def bundle (s : Frame M) (x : M) :=
  s.set fun y => ∃ a : Element, s.tag a.1 = x ∧ s.elt a = y

def nats (s : Frame M) := s.set fun x => ∃ n, s.dig n = x

def small (s : Frame M) := s.set fun x => ∃ A, s.tag A = x
end Frame
namespace Fits
variable {s : Frame M} (a : Fits s)
include a

theorem sameIn {x y} : showIn s x = showIn s y ↔ x = y := (bijective a).1 _ _

theorem pre (y : M) : ∃ x, showIn s x = y := (bijective a).2 _

theorem numeral (n) : showIn s (digit n) = s.dig n := display a _

theorem label (A) : showIn s (tag A) = s.tag A := display a _

theorem item (A) (x : A) : showIn s (token A x) = s.elt ⟨A,x⟩ := display a _

theorem joined (x y) :
    showIn s (pair x y) = s.join (showIn s x) (showIn s y) := display a _

theorem every {p : Signal → Prop} {q : M → Prop} (t : ∀ x, p x ↔ q (showIn s x)) :
    (∀ x, p x) ↔ ∀ y, q y := by
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := a.pre y
    exact (t x).mp (h x)
  exact fun h x => (t x).mpr (h _)

theorem some {p : Signal → Prop} {q : M → Prop} (t : ∀ x, p x ↔ q (showIn s x)) :
    (∃ x, p x) ↔ ∃ y, q y := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(t x).mp h⟩
  rintro ⟨y,h⟩
  obtain ⟨x,rfl⟩ := a.pre y
  exact ⟨x,(t x).mpr h⟩

theorem portMap {P : Signal → Prop} {Q : M → Prop} (h : ∀ x, P x ↔ Q (showIn s x)) :
    showIn s (port P) = s.set Q := by
  by_cases b : narrow P
  · obtain ⟨I,f,r⟩ := (rangeCriterion (digit 0) P).mp b
    rw [portOn r,bank,display a,fold]
    apply congrArg s.set
    funext y
    obtain ⟨x,rfl⟩ := a.pre y
    apply propext
    change (∃ i, showIn s (f i) = showIn s x) ↔ _
    simp only [a.sameIn,← h,r]
  have u : ¬ narrow Q := by
    intro t
    obtain ⟨I,f,r⟩ := (rangeCriterion (s.dig 0) Q).mp t
    have v (i) := a.pre (f i)
    apply b
    apply (rangeCriterion (digit 0) P).mpr
    refine ⟨I,fun i => choose (v i),?_⟩
    intro x
    rw [h,r]
    exact exists_congr fun i => by rw [← a.sameIn (x:=choose (v i)),show showIn s (choose (v i)) = f i from choose_spec (v i)]
  rw [port,dite_eq_right (fun q => b ((rangeCriterion (digit 0) _).mpr q)),a.numeral]
  exact (a.2.1.2.2.2.2.2 Q u).symm

theorem inside (x y) : has x y ↔ s.contains (showIn s x) (showIn s y) := by
  constructor
  · rintro ⟨I,f,rfl,j,rfl⟩
    refine ⟨_, image (s.dig 0) (fun i => showIn s (f i)),?_,j,rfl⟩
    rw [bank,display a]
    rfl
  rintro ⟨P,w,h,yin⟩
  obtain ⟨I,f,r⟩ := (rangeCriterion (s.dig 0) P).mp w
  have v (i) := a.pre (f i)
  let g := fun i => choose (v i)
  have z (i) : showIn s (g i) = f i := choose_spec (v i)
  have k : x = bank g := by
    apply a.sameIn.mp
    rw [h,bank,display a,fold]
    apply congrArg s.set
    funext t
    apply propext
    change P t ↔ ∃ i, showIn s (g i) = t
    simp only [z,r]
  obtain ⟨i,e⟩ := (r _).mp yin
  exact ⟨I,g,k,i,a.sameIn.mp ((z i).trans e)⟩
end Fits
end
end Etching

/- EtchingLookup -/
namespace Etching
open Classical Kinetic
noncomputable section
namespace Fits
variable {M : Type 2} {s : Frame M} (a : Fits s)
include a

theorem take {P : Signal → Prop} {Q : M → Prop} (h : ∀ x, P x ↔ Q (showIn s x)) :
    showIn s (takeOne P) = s.select Q := by
  have t (x) : (P x ∧ ∀ y, P y → x = y) ↔
      (Q (showIn s x) ∧ ∀ y, Q y → showIn s x = y) := by
    refine and_congr (h x) (a.every (fun y => ?_))
    rw [h,a.sameIn]
  have g := a.some (p:=fun x => P x ∧ ∀ y, P y → x = y)
    (q:=fun x => Q x ∧ ∀ y, Q y → x = y) t
  rw [takeOne,Frame.select,Frame.singleOr]
  split
  · rename_i b
    rw [dite_eq_left (g.mp b)]
    exact ((t _).mp (choose_spec b)).2 _ (choose_spec (g.mp b)).1
  rename_i b
  rw [dite_eq_right (mt g.mpr b),a.numeral]

theorem scalar (x) : value x = s.count (showIn s x) := by
  have r (n) : digit n = x ↔ s.dig n = showIn s x := by rw [← a.numeral,a.sameIn]
  have t (n) : digit n = x ↔ (s.dig n = showIn s x ∧ ∀ m, s.dig m = showIn s x → n = m) :=
    ⟨fun e => ⟨(r n).mp e,fun m q => digitEq.mp (e.trans ((r m).mpr q).symm)⟩,
     fun l => (r n).mpr l.1⟩
  have g := exists_congr t
  rw [value,Frame.count,Frame.singleOr]
  split
  · rename_i p
    rw [dite_eq_left (g.mp p)]
    exact digitEq.mp ((choose_spec p).trans ((t _).mpr (choose_spec (g.mp p))).symm)
  rename_i p
  rw [dite_eq_right (mt g.mpr p)]

theorem leftSide (w) : showIn s (left w) = s.fst (showIn s w) := by
  apply a.take
  intro x
  apply a.some
  intro y
  rw [← a.joined,a.sameIn]

theorem rightSide (w) : showIn s (right w) = s.snd (showIn s w) := by
  apply a.take
  intro x
  apply a.some
  intro y
  rw [← a.joined,a.sameIn]

theorem lookup (w x) :
    showIn s (look w x) = s.read (showIn s w) (showIn s x) := by
  apply a.take
  intro y
  rw [a.inside,a.joined]

theorem cross (x) : showIn s (tokens x) = s.bundle (showIn s x) := by
  apply a.portMap
  intro t
  constructor
  · rintro ⟨A,b,q,rfl⟩
    exact ⟨⟨A,b⟩,(a.label A).symm.trans (congrArg _ q),(a.item A b).symm⟩
  rintro ⟨⟨A,b⟩,u,v⟩
  exact ⟨A,b,a.sameIn.mp ((a.label _).trans u),a.sameIn.mp ((a.item _ _).trans v)⟩

theorem numSet : showIn s numbers = s.nats := by
  have h : port (fun x => ∃ n, digit n = x) = numbers := by
    rw [numbers]
    apply portOn
    intro x
    exact ⟨fun ⟨n,e⟩ => ⟨⟨n⟩,e⟩,fun ⟨n,e⟩ => ⟨n.down,e⟩⟩
  rw [← h]
  apply a.portMap
  exact fun _ => exists_congr (fun _ => by rw [← a.numeral,a.sameIn])

theorem labelSet : showIn s labels = s.small := by
  have h : port (fun x => ∃ A, tag A = x) = labels :=
    portOn (f:=tag) (fun _ => Iff.rfl)
  rw [← h]
  apply a.portMap
  exact fun _ => exists_congr (fun _ => by rw [← a.label,a.sameIn])

theorem mark {p q : Prop} [Decidable q] (r : p ↔ q) :
    showIn s (flag p) = (if q then s.dig 1 else s.dig 0) := by
  rw [flag]
  by_cases h : p
  · rw [ite_eq_left h,ite_eq_left (r.mp h),a.numeral]
  rw [ite_eq_right h,ite_eq_right (mt r.mpr h),a.numeral]
end Fits
end
end Etching

/- EtchingFlow -/
namespace Etching
open Classical Kinetic
noncomputable section
variable {M : Type 2}
namespace Frame

abbrev Wire (M : Type 2) := M → M

abbrev Bank (M : Type 2) := List (Wire M)

def start (s : Frame M) : Bank M :=
  [id,s.fst,s.snd,fun x => s.dig (s.count x + 1),s.bundle,fun _ => s.dig 0,
    fun _ => s.nats,fun _ => s.small]

def off (s : Frame M) (f : Wire M) : Wire M :=
  fun x => if ¬ f x = s.dig 1 then s.dig 1 else s.dig 0

def gather (s : Frame M) (f : Wire M) : Wire M :=
  fun x => s.set fun y => f (s.join x y) = s.dig 1

def unit (s : Frame M) (f : Wire M) : Wire M :=
  fun x => s.select (s.contains (f x))

def bond (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => s.join (f x) (g x)

def ramify (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => s.set (fun v => ∃ y, s.contains (f x) y ∧ s.join y (g (s.join x y)) = v)

def sameAt (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => if f x = g x then s.dig 1 else s.dig 0

def inAt (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => if s.contains (f x) (g x) then s.dig 1 else s.dig 0

def access (s : Frame M) (f g : Wire M) : Wire M :=
  fun x => s.read (f x) (g x)

def single (s : Frame M) := [s.off,s.gather,s.unit]

def double (s : Frame M) := [s.bond,fun f g x => f (g x),s.ramify,s.sameAt,s.inAt,s.access]
end Frame
namespace Fits
open Frame
variable {s : Frame M} (a : Fits s)

def move (a : Fits s) (f : Channel) : Wire M :=
  fun y => showIn s (f (choose (a.pre y)))

theorem atPoint (f x) : a.move f (showIn s x) = showIn s (f x) := by
  have e := choose_spec (a.pre (showIn s x))
  rw [move,a.sameIn.mp e]

theorem agrees {f g} (w : ∀ x, showIn s (f x) = g (showIn s x)) :
    a.move f = g := by
  funext y
  obtain ⟨x,rfl⟩ := a.pre y
  exact (a.atPoint _ _).trans (w _)

theorem origin : starts.map a.move = s.start := by
  have l : a.move id = id := a.agrees fun _ => rfl
  have e : a.move step = fun x => s.dig (s.count x + 1) :=
    a.agrees fun x => by rw [step,a.numeral,a.scalar]
  simp only [starts,start,List.map_cons,List.map_nil,l,e,a.agrees a.leftSide,a.agrees a.rightSide,
    a.agrees a.cross,a.agrees (f:=fun _ => digit 0) (g:=fun _ => s.dig 0) (fun _ => a.numeral 0),
    a.agrees (f:=fun _ => numbers) (g:=fun _ => s.nats) (fun _ => a.numSet),
    a.agrees (f:=fun _ => labels) (g:=fun _ => s.small) (fun _ => a.labelSet)]

theorem invert (f) : a.move (inverter f) = s.off (a.move f) := by
  apply a.agrees
  intro x
  rw [inverter,off,a.atPoint]
  exact a.mark (by rw [on,← a.numeral,a.sameIn])

theorem collectAll (f) : a.move (collect f) = s.gather (a.move f) := by
  apply a.agrees
  intro x
  apply a.portMap
  intro y
  rw [on,← a.joined,a.atPoint,← a.numeral,a.sameIn]

theorem alone (f) : a.move (isolate f) = s.unit (a.move f) := by
  apply a.agrees
  intro x
  rw [unit,a.atPoint]
  exact a.take (a.inside _)

theorem connect (f g) : a.move (contact f g) = s.bond (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [bond,contact,a.atPoint,a.atPoint,a.joined]

theorem composition (f g) : a.move (through f g) = fun x => a.move f (a.move g x) := by
  apply a.agrees
  intro x
  rw [a.atPoint,a.atPoint]
  rfl

theorem graphMap (f g) : a.move (parallel f g) = s.ramify (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  apply a.portMap
  intro v
  apply a.some
  intro y
  rw [a.atPoint,← a.joined,a.atPoint,← a.joined,a.sameIn,a.inside]

theorem compare (f g) : a.move (compareAt f g) = s.sameAt (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [sameAt,compareAt,a.atPoint,a.atPoint]
  exact a.mark a.sameIn.symm

theorem member (f g) : a.move (Kinetic.inside f g) = s.inAt (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [inAt,Kinetic.inside,a.atPoint,a.atPoint]
  exact a.mark (a.inside _ _)

theorem decode (f g) : a.move (decodeAt f g) = s.access (a.move f) (a.move g) := by
  apply a.agrees
  intro x
  rw [access,decodeAt,a.atPoint,a.atPoint,a.lookup]
end Fits
end
end Etching

/- EtchingClock -/
namespace Etching
open Classical Kinetic
noncomputable section
variable {M : Type 2}
namespace Frame

def volume (s : Frame M) : Bank M → Nat
  | [] => 1
  | f :: l => s.volume l + 2^(s.count (f (s.dig 0))) * s.volume l.tail
termination_by l => l.length
decreasing_by all_goals simp <;> omega

def grow (s : Frame M) (l : Bank M) : Bank M :=
  (fun _ => s.dig (s.volume l)) :: l ++
    s.single.flatMap (fun u => l.map u) ++
    s.double.flatMap (fun b => l.flatMap (fun f => l.map (b f)))

def epoch (s : Frame M) : Nat → Bank M
  | 0 => s.start
  | n+1 => s.grow (s.epoch n)

def tick (s : Frame M) : Nat → Nat
  | 0 => 0
  | n+1 => s.volume (s.epoch (s.tick n))
end Frame
namespace Fits
open Frame
variable {s : Frame M} (a : Fits s)

theorem sameVolume (l : Line) : total l = s.volume (l.map a.move) := by
  induction l using total.induct with
  | case1 => rw [total,List.map_nil,volume]
  | case2 f l ih j =>
    have r : l.tail.map a.move = (l.map a.move).tail := by cases l <;> rfl
    rw [total,List.map_cons,volume,ih,j,r,active,lamps,a.scalar,← a.atPoint,a.numeral]

theorem sameSingle (l : Line) :
    (unary.flatMap (fun u => l.map u)).map a.move = s.single.flatMap (fun u => (l.map a.move).map u) := by
  have n : a.move ∘ inverter = s.off ∘ a.move := funext (a.invert)
  have u : a.move ∘ collect = s.gather ∘ a.move := funext (a.collectAll)
  have w : a.move ∘ isolate = s.unit ∘ a.move := funext (a.alone)
  simp only [unary,single,List.flatMap_cons,List.flatMap_nil,List.map_append,
    List.map_nil,List.map_map,n,u,w]

theorem twoAt (l : Line) {b : Channel → Channel → Channel} {c : Wire M → Wire M → Wire M}
    (e : ∀ f g, a.move (b f g) = c (a.move f) (a.move g)) :
    (l.flatMap fun f => l.map (b f)).map a.move =
    (l.map a.move).flatMap fun f => (l.map a.move).map (c f) := by
  rw [List.map_flatMap,List.flatMap_map]
  congr 1
  funext f
  rw [List.map_map,List.map_map]
  exact congrArg (fun q => l.map q) (funext (e f))

theorem sameDouble (l : Line) :
    (binary.flatMap fun b => l.flatMap fun f => l.map (b f)).map a.move =
    s.double.flatMap fun b => (l.map a.move).flatMap fun f => (l.map a.move).map (b f) := by
  have w := a.twoAt l (b:=through) (c:=fun f g x => f (g x)) a.composition
  simp only [binary,double,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_nil]
  rw [a.twoAt l a.connect,w,a.twoAt l a.graphMap,a.twoAt l a.compare,
    a.twoAt l a.member,a.twoAt l a.decode]

theorem agreesOnGrowth (l) : (spawn l).map a.move = s.grow (l.map a.move) := by
  rw [spawn,grow,List.map_append,List.map_append,List.map_cons,a.sameSingle,a.sameDouble]
  have e : a.move (fun _ => digit (total l)) = fun _ => s.dig (s.volume (l.map a.move)) :=
    a.agrees (fun _ => by rw [a.numeral,a.sameVolume])
  rw [e]

theorem sameRow (n) : (row n).map a.move = s.epoch n := by
  induction n with
  | zero => exact a.origin
  | succ n ih => rw [row,epoch,a.agreesOnGrowth,ih]

include a in
theorem sameTick (k) : pulse k = s.tick k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pulse,tick,heat,a.sameVolume,a.sameRow,ih]
end Fits
end
end Etching

/- EtchingFocus -/
namespace Etching
open Census Kinetic
noncomputable section

def focus {M} (s : Frame M) := s.tick (s.tick (s.tick 64))

def reaches (M : Type 2) (n : Nat) :=
  ∃ (d : Nat → M) (t : Type → M) (u : Element → M)
    (j : M → M → M) (b : (M → Prop) → M),
    grades d t u j b ∧ separated d t u j b ∧ generated d t u j b ∧
    focus ⟨d,t,u,j,b⟩ = n

theorem focusEq {M} {s : Frame M} (a : Fits s) :
    focus s = pulse (pulse capacitor) := by
  rw [focus,← a.sameTick,← a.sameTick,← a.sameTick]
  rfl

theorem identifies (n) : (∃ M, reaches M n) ↔ pulse (pulse capacitor) = n := by
  constructor
  · rintro ⟨M,d,t,u,p,b,h,j,v,f⟩
    have a : Fits ⟨d,t,u,p,b⟩ := ⟨h,j,v⟩
    exact (focusEq a).symm.trans f
  rintro rfl
  exact ⟨_,canonical.dig,canonical.tag,canonical.elt,canonical.join,canonical.set,
    canonicalGrades,canonicalSeparation,canonicalGenerated,focusEq canonicalFits⟩
end
end Etching

/- CensusParameters -/
namespace Census
open Classical Etching
noncomputable section
universe u v
variable {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M}

/-- The five parameter maps can all be read from the present tuple. -/
structure Coordinates (e : Env I) (s : ∀ M, I M → Frame M) : Prop where
  dig : Visible (F:=arrows (constant Nat) points) e (fun M i => (s M i).dig) 8
  tag : Visible (F:=arrows (constant Type) points) e (fun M i => (s M i).tag) 8
  elt : Visible (F:=arrows (constant Element) points) e (fun M i => (s M i).elt) 8
  join : Visible (F:=arrows points (arrows points points)) e (fun M i => (s M i).join) 8
  set : Visible (F:=arrows (arrows points (constant Prop)) points) e (fun M i => (s M i).set) 8

theorem Coordinates.pack {d t u j b} {n₁ n₂ n₃ n₄ n₅}
    (hd : Visible (F:=arrows (constant Nat) points) e d n₁)
    (ht : Visible (F:=arrows (constant Type) points) e t n₂)
    (hu : Visible (F:=arrows (constant Element) points) e u n₃)
    (hj : Visible (F:=arrows points (arrows points points)) e j n₄)
    (hb : Visible (F:=arrows (arrows points (constant Prop)) points) e b n₅)
    (l : n₁ ≤ 8 ∧ n₂ ≤ 8 ∧ n₃ ≤ 8 ∧ n₄ ≤ 8 ∧ n₅ ≤ 8) :
    Coordinates e (fun M i => ⟨d M i,t M i,u M i,j M i,b M i⟩) :=
  ⟨hd.grow l.1,ht.grow l.2.1,hu.grow l.2.2.1,hj.grow l.2.2.2.1,hb.grow l.2.2.2.2⟩

theorem Domain.fix {F : Sorts.{v}} [Chart F] {n} (a : Domain F n) (b : n ≤ 16) :
    Domain F 16 := a.raise b
end
end Census

/- CensusClass -/
namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_narrow {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows points (constant Prop)) (constant Prop))) e (fun M _ => @Etching.narrow M) 100 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.truth
    let h2 := e.with (arrows points (constant Prop))
    let h3 := h2.with (constant (Type 1))
    let h4 := Domain.member.arrow Domain.obj
    let h5 := h3.with (arrows (constant Member) points)
    let h6 := h5.with points
    let h11 := Domain.obj.last h5
    let h13 := h6.with (constant Member)
    let h14 := Domain.member.last h6
    let h26 := ((((h4.last h3).under Domain.obj).under Domain.member).ap h14).test (h11.under Domain.member)
    let h27 := ((h14.fiber).test ((((Domain.index.last h2).under h4).under Domain.obj).under Domain.member)).and h26
    let h29 := (((((h1.last e).under Domain.index).under h4).under Domain.obj).ap h11).iff (Domain.member.some h27)
    exact (h1.abstract Domain.truth (Domain.index.some (h4.some (Domain.obj.every h29))))
  decide

theorem Visible.l_grades {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows (constant Nat) points) (arrows (arrows (constant Type) points) (arrows (arrows (constant Element) points) (arrows (arrows points (arrows points points)) (arrows (arrows (arrows points (constant Prop)) points) (constant Prop))))))) e (fun M _ => @Etching.grades M) 200 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.obj
    let h2 := e.with (arrows (constant Nat) points)
    let h3 := Domain.fam.arrow Domain.obj
    let h4 := h2.with (arrows (constant Type) points)
    let h5 := Domain.element.arrow Domain.obj
    let h6 := h4.with (arrows (constant Element) points)
    let h8 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h9 := h6.with (arrows points (arrows points points))
    let h10 := Domain.obj.arrow Domain.truth
    let h11 := h10.arrow Domain.obj
    let h12 := h9.with (arrows (arrows points (constant Prop)) points)
    let h13 := Domain.obj.arrow Domain.num
    let h14 := h12.with (arrows points (constant Nat))
    let h16 := h13.last h12
    let h25 := Domain.num.last h14
    let h26 := (((((((h1.last e).under h3).under h5).under h8).under h11).under h13).under Domain.num).ap h25
    let h30 := Domain.num.every (((h16.under Domain.num).ap h26).test (Visible.nat 0 (h14.with (constant Nat))))
    let h40 := ((((((h3.last h2).under h5).under h8).under h11).under h13).under Domain.fam).ap (Domain.fam.last h14)
    let h44 := Domain.fam.every (((h16.under Domain.fam).ap h40).test (Visible.nat 1 (h14.with (constant Type))))
    let h53 := (((((h5.last h4).under h8).under h11).under h13).under Domain.element).ap (Domain.element.last h14)
    let h56 := ((h16.under Domain.element).ap h53).test (Visible.nat 2 (h14.with (constant Element)))
    let h58 := h14.with points
    let h68 := (Domain.obj.last h14).under Domain.obj
    let h70 := Domain.obj.last h58
    let h71 := ((((((h8.last h6).under h11).under h13).under Domain.obj).under Domain.obj).ap h68).ap h70
    let h74 := (((h16.under Domain.obj).under Domain.obj).ap h71).test (Visible.nat 3 (h58.with points))
    let h77 := h14.with (arrows points (constant Prop))
    let h79 := h10.last h14
    let h88 := ((h16.under h10).ap ((((h11.last h9).under h13).under h10).ap h79)).test (Visible.nat 4 h77)
    let h91 := (Domain.obj.every (Domain.obj.every h74)).and (h10.every (((Visible.l_narrow h77).ap h79).imp h88))
    let h96 := h11.abstract Domain.truth (h13.some (h30.and (h44.and ((Domain.element.every h56).and h91))))
    let h97 := h11.arrow Domain.truth
    let h99 := h8.arrow h97
    let h101 := h5.arrow h99
    exact (h1.abstract (h3.arrow h101) (h3.abstract h101 (h5.abstract h99 (h8.abstract h97 h96))))
  decide

theorem Visible.l_separated {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows (constant Nat) points) (arrows (arrows (constant Type) points) (arrows (arrows (constant Element) points) (arrows (arrows points (arrows points points)) (arrows (arrows (arrows points (constant Prop)) points) (constant Prop))))))) e (fun M _ => @Etching.separated M) 300 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.obj
    let h2 := e.with (arrows (constant Nat) points)
    let h3 := Domain.fam.arrow Domain.obj
    let h4 := h2.with (arrows (constant Type) points)
    let h5 := Domain.element.arrow Domain.obj
    let h6 := h4.with (arrows (constant Element) points)
    let h8 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h9 := h6.with (arrows points (arrows points points))
    let h10 := Domain.obj.arrow Domain.truth
    let h11 := h10.arrow Domain.obj
    let h12 := h9.with (arrows (arrows points (constant Prop)) points)
    let h13 := h12.with (constant Nat)
    let h14 := h13.with (constant Nat)
    let h19 := ((((h1.last e).under h3).under h5).under h8).under h11
    let h21 := (h19.under Domain.num).under Domain.num
    let h23 := (Domain.num.last h12).under Domain.num
    let h25 := Domain.num.last h13
    let h32 := h12.with (constant Type)
    let h33 := h32.with (constant Type)
    let h39 := (((((h3.last h2).under h5).under h8).under h11).under Domain.fam).under Domain.fam
    let h41 := (Domain.fam.last h12).under Domain.fam
    let h43 := Domain.fam.last h32
    let h50 := h12.with (constant Element)
    let h51 := h50.with (constant Element)
    let h56 := ((((h5.last h4).under h8).under h11).under Domain.element).under Domain.element
    let h58 := (Domain.element.last h12).under Domain.element
    let h60 := Domain.element.last h50
    let h66 := Domain.element.every (Domain.element.every (((h56.ap h58).test (h56.ap h60)).imp (h58.test h60)))
    let h67 := h12.with points
    let h68 := h67.with points
    let h69 := h68.with points
    let h70 := h69.with points
    let h76 := (((((h8.last h6).under h11).under Domain.obj).under Domain.obj).under Domain.obj).under Domain.obj
    let h80 := (((Domain.obj.last h12).under Domain.obj).under Domain.obj).under Domain.obj
    let h84 := ((Domain.obj.last h67).under Domain.obj).under Domain.obj
    let h87 := (Domain.obj.last h68).under Domain.obj
    let h89 := Domain.obj.last h69
    let h95 := (((h76.ap h80).ap h84).test ((h76.ap h87).ap h89)).imp ((h80.test h87).and (h84.test h89))
    let h100 := h12.with (arrows points (constant Prop))
    let h102 := Visible.l_narrow (h100.with (arrows points (constant Prop)))
    let h103 := h10.last h12
    let h104 := h103.under h10
    let h106 := h10.last h100
    let h109 := (h11.last h9).under h10
    let h110 := h109.under h10
    let h117 := (h102.ap h104).imp ((h102.ap h106).imp (((h110.ap h104).test (h110.ap h106)).imp (h104.test h106)))
    let h127 := (h109.ap h103).test ((h19.under h10).ap (Visible.nat 0 h100))
    let h130 := (h10.every (h10.every h117)).and (h10.every ((((Visible.l_narrow h100).ap h103).neg).imp h127))
    let h132 := h66.and ((Domain.obj.every (Domain.obj.every (Domain.obj.every (Domain.obj.every h95)))).and h130)
    let h133 := (Domain.fam.every (Domain.fam.every (((h39.ap h41).test (h39.ap h43)).imp (h41.test h43)))).and h132
    let h134 := (Domain.num.every (Domain.num.every (((h21.ap h23).test (h21.ap h25)).imp (h23.test h25)))).and h133
    let h136 := h11.arrow Domain.truth
    let h138 := h8.arrow h136
    let h140 := h5.arrow h138
    let h141 := h3.abstract h140 (h5.abstract h138 (h8.abstract h136 (h11.abstract Domain.truth h134)))
    exact (h1.abstract (h3.arrow h140) h141)
  decide

theorem Visible.l_generated {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (arrows (constant Nat) points) (arrows (arrows (constant Type) points) (arrows (arrows (constant Element) points) (arrows (arrows points (arrows points points)) (arrows (arrows (arrows points (constant Prop)) points) (constant Prop))))))) e (fun M _ => @Etching.generated M) 400 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.obj
    let h2 := e.with (arrows (constant Nat) points)
    let h3 := Domain.fam.arrow Domain.obj
    let h4 := h2.with (arrows (constant Type) points)
    let h5 := Domain.element.arrow Domain.obj
    let h6 := h4.with (arrows (constant Element) points)
    let h8 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h9 := h6.with (arrows points (arrows points points))
    let h10 := Domain.obj.arrow Domain.truth
    let h11 := h10.arrow Domain.obj
    let h12 := h9.with (arrows (arrows points (constant Prop)) points)
    let h13 := h12.with (arrows points (constant Prop))
    let h14 := h13.with (constant Nat)
    let h15 := h10.last h12
    let h24 := Domain.num.last h13
    let h25 := (((((((h1.last e).under h3).under h5).under h8).under h11).under h10).under Domain.num).ap h24
    let h28 := h13.with (constant Type)
    let h37 := ((((((h3.last h2).under h5).under h8).under h11).under h10).under Domain.fam).ap (Domain.fam.last h13)
    let h40 := h13.with (constant Element)
    let h48 := (((((h5.last h4).under h8).under h11).under h10).under Domain.element).ap (Domain.element.last h13)
    let h51 := h13.with points
    let h52 := h51.with points
    let h53 := h15.under Domain.obj
    let h54 := h53.under Domain.obj
    let h55 := Domain.obj.last h13
    let h56 := h55.under Domain.obj
    let h58 := Domain.obj.last h51
    let h67 := h54.ap (((((((h8.last h6).under h11).under h10).under Domain.obj).under Domain.obj).ap h56).ap h58)
    let h72 := h13.with (arrows points (constant Prop))
    let h74 := h10.last h13
    let h76 := h72.with points
    let h78 := Domain.obj.last h72
    let h80 := h15.under h10
    let h89 := h80.ap ((((h11.last h9).under h10).under h10).ap h74)
    let h90 := (Domain.obj.every (((h74.under Domain.obj).ap h78).imp ((h80.under Domain.obj).ap h78))).imp h89
    let h95 := (h10.every (((Visible.l_narrow h72).ap h74).imp h90)).imp (Domain.obj.every (h53.ap h55))
    let h96 := (Domain.obj.every (Domain.obj.every ((h54.ap h56).imp ((h54.ap h58).imp h67)))).imp h95
    let h97 := (Domain.element.every ((h15.under Domain.element).ap h48)).imp h96
    let h98 := (Domain.fam.every ((h15.under Domain.fam).ap h37)).imp h97
    let h101 := h11.abstract Domain.truth (h10.every ((Domain.num.every ((h15.under Domain.num).ap h25)).imp h98))
    let h102 := h11.arrow Domain.truth
    let h104 := h8.arrow h102
    let h106 := h5.arrow h104
    exact (h1.abstract (h3.arrow h106) (h3.abstract h106 (h5.abstract h104 (h8.abstract h102 h101))))
  decide
end
end Census

/- CensusArithmetic -/
namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_add {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Nat)))) e (fun _ _ => Nat.add) 100 := by
  apply Visible.grow
  · let h2 := Domain.num.arrow (Domain.num.arrow Domain.num)
    let h3 := e.with (arrows (constant Nat) (arrows (constant Nat) (constant Nat)))
    let h4 := h3.with (constant Nat)
    let h6 := (h2.last e).under Domain.num
    let h7 := Domain.num.last h3
    let h13 := h4.with (constant Nat)
    let h16 := (h6.under Domain.num).ap (h7.under Domain.num)
    let h17 := Domain.num.last h4
    let h24 := Domain.num.every (Domain.num.every ((h16.ap (h17.succ)).test ((h16.ap h17).succ)))
    refine h2.solve ((Domain.num.every (((h6.ap h7).ap (Visible.nat 0 h4)).test h7)).and h24) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Visible.l_mul {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Nat)))) e (fun _ _ => Nat.mul) 200 := by
  apply Visible.grow
  · let h2 := Domain.num.arrow (Domain.num.arrow Domain.num)
    let h3 := e.with (arrows (constant Nat) (arrows (constant Nat) (constant Nat)))
    let h4 := h3.with (constant Nat)
    let h6 := (h2.last e).under Domain.num
    let h7 := Domain.num.last h3
    let h9 := Visible.nat 0 h4
    let h15 := h7.under Domain.num
    let h16 := (h6.under Domain.num).ap h15
    let h17 := Domain.num.last h4
    let h24 := (h16.ap (h17.succ)).test (((Visible.l_add (h4.with (constant Nat))).ap (h16.ap h17)).ap h15)
    let h27 := (Domain.num.every (((h6.ap h7).ap h9).test h9)).and (Domain.num.every (Domain.num.every h24))
    refine h2.solve h27 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Visible.l_pow {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Nat)))) e (fun _ _ => Nat.pow) 300 := by
  apply Visible.grow
  · let h2 := Domain.num.arrow (Domain.num.arrow Domain.num)
    let h3 := e.with (arrows (constant Nat) (arrows (constant Nat) (constant Nat)))
    let h4 := h3.with (constant Nat)
    let h6 := (h2.last e).under Domain.num
    let h7 := Domain.num.last h3
    let h16 := h7.under Domain.num
    let h17 := (h6.under Domain.num).ap h16
    let h18 := Domain.num.last h4
    let h25 := (h17.ap (h18.succ)).test (((Visible.l_mul (h4.with (constant Nat))).ap (h17.ap h18)).ap h16)
    let h27 := Domain.num.every (Domain.num.every h25)
    refine h2.solve ((Domain.num.every (((h6.ap h7).ap (Visible.nat 0 h4)).test (Visible.nat 1 h4))).and h27) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext x y
      induction y with
      | zero => rw [a]; rfl
      | succ k ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  decide

theorem Visible.l_lt {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (arrows (constant Nat) (constant Prop)))) e (fun _ _ => Nat.lt) 160 := by
  apply Visible.grow
  · let h1 := e.with (constant Nat)
    let h2 := h1.with (constant Nat)
    let h8 := (Visible.l_add (h2.with (constant Nat))).ap (((Domain.num.last e).under Domain.num).under Domain.num)
    let h15 := Domain.num.some ((h8.ap ((Domain.num.last h2).succ)).test ((Domain.num.last h1).under Domain.num))
    refine (Domain.num.abstract (Domain.num.arrow Domain.truth) (Domain.num.abstract Domain.truth h15)).congr ?_
    intro M i
    funext a b
    apply propext
    change Nat at a b
    change (∃ k : Nat, a + (k+1) = b) ↔ a < b
    constructor
    · rintro ⟨k,w⟩
      omega
    intro h
    exact ⟨b-(a+1),by omega⟩
  decide
end
end Census

/- CensusPick -/
namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_singleOr {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) :
    Visible (F:=(arrows F (arrows (arrows F (constant Prop)) F))) e (fun M _ => @Frame.singleOr (F M)) 110 := by
  apply Visible.grow
  · let h1 := zF.arrow Domain.truth
    let h3 := zF.arrow (h1.arrow zF)
    let h4 := e.with (arrows F (arrows (arrows F (constant Prop)) F))
    let h5 := h4.with F
    let h6 := h5.with (arrows F (constant Prop))
    let h7 := h6.with F
    let h8 := h1.last h5
    let h9 := h8.under zF
    let h10 := zF.last h6
    let h12 := h7.with F
    let h14 := zF.last h7
    let h20 := (h9.ap h10).and (zF.every (((h9.under zF).ap h14).imp ((h10.under zF).test h14)))
    let h23 := ((h3.last e).under zF).under h1
    let h26 := (zF.last h4).under h1
    let h38 := ((zF.some h20).neg).imp (((h23.ap h26).ap h8).test h26)
    let h40 := h1.every ((zF.every (h20.imp ((((h23.under zF).ap (h26.under zF)).ap h9).test h10))).and h38)
    refine h3.solve (zF.every h40) ?_
    intro M i f
    dsimp only
    constructor
    · intro h
      funext z P
      rw [Frame.singleOr]
      split
      · rename_i p
        exact ((h z P).1 _ (choose_spec p)).symm
      rename_i p
      exact ((h z P).2 p).symm
    rintro rfl z P
    constructor
    · rintro x ⟨a,t⟩
      have w : ∃ x, P x ∧ ∀ y, P y → x = y := ⟨x,a,t⟩
      rw [Frame.singleOr,dite_eq_left w]
      exact (choose_spec w).2 _ a
    intro h
    rw [Frame.singleOr,dite_eq_right h]
  decide

theorem Visible.l_select {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points (constant Prop)) points)) e (fun M i => @Etching.Frame.select M (s M i)) 250 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.truth
    let h2 := e.with (arrows points (constant Prop))
    let h9 := (Visible.l_singleOr h2 (Domain.obj.fix (by decide))).ap (((z.dig).under h1).ap (Visible.nat 0 h2))
    exact (h1.abstract Domain.obj (h9.ap (h1.last e)))
  decide

theorem Visible.l_count {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points (constant Nat))) e (fun M i => @Etching.Frame.count M (s M i)) 335 := by
  apply Visible.grow
  · let h1 := e.with points
    let h6 := h1.with (constant Nat)
    let h13 := (Domain.obj.last e).under Domain.num
    let h14 := ((((z.dig).under Domain.obj).under Domain.num).ap (Domain.num.last h1)).test h13
    let h15 := Domain.num.abstract Domain.truth h14
    let h16 := ((Visible.l_singleOr h1 (Domain.num.fix (by decide))).ap (Visible.nat 0 h1)).ap h15
    exact (Domain.obj.abstract Domain.num h16)
  decide

theorem Visible.l_contains {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points (arrows points (constant Prop)))) e (fun M i => @Etching.Frame.contains M (s M i)) 420 := by
  apply Visible.grow
  · let h1 := e.with points
    let h2 := h1.with points
    let h3 := Domain.obj.arrow Domain.truth
    let h6 := h3.last h2
    let h15 := ((((z.set).under Domain.obj).under Domain.obj).under h3).ap h6
    let h19 := h6.ap ((Domain.obj.last h1).under h3)
    let h20 := ((((Domain.obj.last e).under Domain.obj).under h3).test h15).and h19
    let h22 := h3.some (((Visible.l_narrow (h2.with (arrows points (constant Prop)))).ap h6).and h20)
    exact (Domain.obj.abstract h3 (Domain.obj.abstract Domain.truth h22))
  decide

theorem Visible.l_fst {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points points)) e (fun M i => @Etching.Frame.fst M (s M i)) 505 := by
  apply Visible.grow
  · let h1 := e.with points
    let h4 := h1.with points
    let h5 := h4.with points
    let h14 := (Domain.obj.last h1).under Domain.obj
    let h17 := (((((z.join).under Domain.obj).under Domain.obj).under Domain.obj).ap h14).ap (Domain.obj.last h4)
    let h19 := Domain.obj.some ((((Domain.obj.last e).under Domain.obj).under Domain.obj).test h17)
    let h21 := ((Visible.l_select z).under Domain.obj).ap (Domain.obj.abstract Domain.truth h19)
    exact (Domain.obj.abstract Domain.obj h21)
  decide

theorem Visible.l_snd {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points points)) e (fun M i => @Etching.Frame.snd M (s M i)) 590 := by
  apply Visible.grow
  · let h1 := e.with points
    let h4 := h1.with points
    let h5 := h4.with points
    let h16 := (Domain.obj.last h1).under Domain.obj
    let h17 := (((((z.join).under Domain.obj).under Domain.obj).under Domain.obj).ap (Domain.obj.last h4)).ap h16
    let h19 := Domain.obj.some ((((Domain.obj.last e).under Domain.obj).under Domain.obj).test h17)
    let h21 := ((Visible.l_select z).under Domain.obj).ap (Domain.obj.abstract Domain.truth h19)
    exact (Domain.obj.abstract Domain.obj h21)
  decide

theorem Visible.l_read {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points (arrows points points))) e (fun M i => @Etching.Frame.read M (s M i)) 675 := by
  apply Visible.grow
  · let h1 := e.with points
    let h2 := h1.with points
    let h6 := h2.with points
    let h13 := ((Domain.obj.last e).under Domain.obj).under Domain.obj
    let h20 := (Domain.obj.last h1).under Domain.obj
    let h23 := (((((z.join).under Domain.obj).under Domain.obj).under Domain.obj).ap h20).ap (Domain.obj.last h2)
    let h24 := (((((Visible.l_contains z).under Domain.obj).under Domain.obj).under Domain.obj).ap h13).ap h23
    let h26 := (((Visible.l_select z).under Domain.obj).under Domain.obj).ap (Domain.obj.abstract Domain.truth h24)
    exact (Domain.obj.abstract (Domain.obj.arrow Domain.obj) (Domain.obj.abstract Domain.obj h26))
  decide

theorem Visible.l_bundle {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows points points)) e (fun M i => @Etching.Frame.bundle M (s M i)) 760 := by
  apply Visible.grow
  · let h1 := e.with points
    let h4 := h1.with points
    let h5 := h4.with (constant Element)
    let h10 := Domain.element.last h4
    let h15 := ((Domain.obj.last e).under Domain.obj).under Domain.element
    let h23 := (Domain.obj.last h1).under Domain.element
    let h24 := (((((z.elt).under Domain.obj).under Domain.obj).under Domain.element).ap h10).test h23
    let h25 := ((((((z.tag).under Domain.obj).under Domain.obj).under Domain.element).ap (h10.base)).test h15).and h24
    let h28 := ((z.set).under Domain.obj).ap (Domain.obj.abstract Domain.truth (Domain.element.some h25))
    exact (Domain.obj.abstract Domain.obj h28)
  decide

theorem Visible.l_nats {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=points) e (fun M i => @Etching.Frame.nats M (s M i)) 845 := by
  apply Visible.grow
  · let h2 := e.with points
    let h3 := h2.with (constant Nat)
    let h10 := (Domain.obj.last e).under Domain.num
    let h12 := Domain.num.some (((((z.dig).under Domain.obj).under Domain.num).ap (Domain.num.last h2)).test h10)
    exact ((z.set).ap (Domain.obj.abstract Domain.truth h12))
  decide

theorem Visible.l_small {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=points) e (fun M i => @Etching.Frame.small M (s M i)) 930 := by
  apply Visible.grow
  · let h2 := e.with points
    let h3 := h2.with (constant Type)
    let h10 := (Domain.obj.last e).under Domain.fam
    let h12 := Domain.fam.some (((((z.tag).under Domain.obj).under Domain.fam).ap (Domain.fam.last h2)).test h10)
    exact ((z.set).ap (Domain.obj.abstract Domain.truth h12))
  decide
end
end Census

/- CensusSequence -/
namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_tail {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) :
    Visible (F:=(arrows (series F) (series F))) e (fun M _ => @List.tail (F M)) 120 := by
  apply Visible.grow
  · let h1 := zF.list
    let h2 := h1.arrow h1
    let h3 := e.with (arrows (series F) (series F))
    let h4 := h2.last e
    let h5 := Visible.nil zF h3
    let h8 := h3.with F
    let h9 := h8.with (series F)
    let h14 := h1.last h8
    let h19 := zF.every (h1.every ((((h4.under zF).under h1).ap (((zF.last h3).under h1).cons h14)).test h14))
    refine h2.solve (((h4.ap h5).test h5).and h19) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l
      cases l with
      | nil => exact a.symm
      | cons x l => exact (b x l).symm
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  decide

theorem Visible.l_append {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) :
    Visible (F:=(arrows (series F) (arrows (series F) (series F)))) e (fun M _ => @List.append (F M)) 120 := by
  apply Visible.grow
  · let h1 := zF.list
    let h3 := h1.arrow (h1.arrow h1)
    let h4 := e.with (arrows (series F) (arrows (series F) (series F)))
    let h6 := h3.last e
    let h10 := h1.last h4
    let h14 := h4.with F
    let h15 := h14.with (series F)
    let h16 := h15.with (series F)
    let h19 := ((h6.under zF).under h1).under h1
    let h22 := ((zF.last h4).under h1).under h1
    let h24 := (h1.last h14).under h1
    let h27 := h1.last h15
    let h35 := zF.every (h1.every (h1.every (((h19.ap (h22.cons h24)).ap h27).test (h22.cons ((h19.ap h24).ap h27)))))
    let h36 := (h1.every ((((h6.under h1).ap (Visible.nil zF (h4.with (series F)))).ap h10).test h10)).and h35
    refine h3.solve h36 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l r
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih]; rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide

theorem Visible.l_map {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) {G : Type 2 → Type w} [Chart G] (zG : Domain G 16) :
    Visible (F:=(arrows (arrows F G) (arrows (series F) (series G)))) e (fun M _ => @List.map (F M) (G M)) 120 := by
  apply Visible.grow
  · let h1 := zF.arrow zG
    let h2 := zF.list
    let h5 := h1.arrow (h2.arrow (zG.list))
    let h6 := e.with (arrows (arrows F G) (arrows (series F) (series G)))
    let h7 := h6.with (arrows F G)
    let h9 := (h5.last e).under h1
    let h10 := h1.last h6
    let h17 := h7.with F
    let h18 := h17.with (series F)
    let h22 := (h10.under zF).under h2
    let h23 := ((h9.under zF).under h2).ap h22
    let h25 := (zF.last h7).under h2
    let h26 := h2.last h17
    let h35 := h1.every (zF.every (h2.every ((h23.ap (h25.cons h26)).test ((h22.ap h25).cons (h23.ap h26)))))
    refine h5.solve ((h1.every (((h9.ap h10).ap (Visible.nil zF h7)).test (Visible.nil zG h7))).and h35) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g l
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide

theorem Visible.l_flatMap {I : Sorts.{u}} (e : Env I) {F : Type 2 → Type v} [Chart F] (zF : Domain F 16) {G : Type 2 → Type w} [Chart G] (zG : Domain G 16) :
    Visible (F:=(arrows (arrows F (series G)) (arrows (series F) (series G)))) e (fun M _ => @List.flatMap (F M) (G M)) 200 := by
  apply Visible.grow
  · let h1 := zG.list
    let h2 := zF.arrow h1
    let h3 := zF.list
    let h5 := h2.arrow (h3.arrow h1)
    let h6 := e.with (arrows (arrows F (series G)) (arrows (series F) (series G)))
    let h7 := h6.with (arrows F (series G))
    let h9 := (h5.last e).under h2
    let h10 := h2.last h6
    let h17 := h7.with F
    let h22 := (h10.under zF).under h3
    let h23 := ((h9.under zF).under h3).ap h22
    let h25 := (zF.last h7).under h3
    let h26 := h3.last h17
    let h34 := ((Visible.l_append (h17.with (series F)) (zG.fix (by decide))).ap (h22.ap h25)).ap (h23.ap h26)
    let h38 := h2.every (zF.every (h3.every ((h23.ap (h25.cons h26)).test h34)))
    refine h5.solve ((h2.every (((h9.ap h10).ap (Visible.nil zF h7)).test (Visible.nil zG h7))).and h38) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext g l
      induction l with
      | nil => rw [a];rfl
      | cons x l ih => rw [b,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  decide
end
end Census

/- CensusWires -/
namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_start {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(series (arrows points points))) e (fun M i => @Etching.Frame.start M (s M i)) 1050 := by
  apply Visible.grow
  · let h1 := e.with points
    let h2 := Domain.obj.last e
    let h7 := (z.dig).under Domain.obj
    let h15 := h7.ap (((Visible.l_add h1).ap (((Visible.l_count z).under Domain.obj).ap h2)).ap (Visible.nat 1 h1))
    let h28 := Visible.nil (Domain.obj.arrow Domain.obj) e
    let h29 := (Domain.obj.abstract Domain.obj ((Visible.l_small z).under Domain.obj)).cons h28
    let h30 := (Domain.obj.abstract Domain.obj ((Visible.l_nats z).under Domain.obj)).cons h29
    let h32 := (Visible.l_bundle z).cons ((Domain.obj.abstract Domain.obj (h7.ap (Visible.nat 0 h1))).cons h30)
    let h35 := (Visible.l_fst z).cons ((Visible.l_snd z).cons ((Domain.obj.abstract Domain.obj h15).cons h32))
    exact ((Domain.obj.abstract Domain.obj h2).cons h35)
  decide

theorem Visible.l_off {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows points points))) e (fun M i => @Etching.Frame.off M (s M i)) 1115 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with points
    let h10 := ((z.dig).under h1).under Domain.obj
    let h12 := h10.ap (Visible.nat 1 h3)
    let h16 := h10.ap (Visible.nat 0 h3)
    let h17 := (((((h1.last e).under Domain.obj).ap (Domain.obj.last h2)).test h12).neg).ite h12 h16
    exact (h1.abstract h1 (Domain.obj.abstract Domain.obj h17))
  decide

theorem Visible.l_gather {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows points points))) e (fun M i => @Etching.Frame.gather M (s M i)) 1180 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with points
    let h17 := ((((z.join).under h1).under Domain.obj).under Domain.obj).ap ((Domain.obj.last h2).under Domain.obj)
    let h26 := ((((z.dig).under h1).under Domain.obj).under Domain.obj).ap (Visible.nat 1 (h3.with points))
    let h27 := ((((h1.last e).under Domain.obj).under Domain.obj).ap (h17.ap (Domain.obj.last h3))).test h26
    let h29 := (((z.set).under h1).under Domain.obj).ap (Domain.obj.abstract Domain.truth h27)
    exact (h1.abstract h1 (Domain.obj.abstract Domain.obj h29))
  decide

theorem Visible.l_unit {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows points points))) e (fun M i => @Etching.Frame.unit M (s M i)) 1245 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with points
    let h13 := ((h1.last e).under Domain.obj).ap (Domain.obj.last h2)
    let h14 := (((Visible.l_contains z).under h1).under Domain.obj).ap h13
    let h16 := Domain.obj.abstract Domain.obj ((((Visible.l_select z).under h1).under Domain.obj).ap h14)
    exact (h1.abstract h1 h16)
  decide

theorem Visible.l_bond {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.bond M (s M i)) 1310 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h12 := Domain.obj.last h3
    let h14 := ((((z.join).under h1).under h1).under Domain.obj).ap ((((h1.last e).under h1).under Domain.obj).ap h12)
    let h20 := h1.abstract h1 (Domain.obj.abstract Domain.obj (h14.ap (((h1.last h2).under Domain.obj).ap h12)))
    exact (h1.abstract (h1.arrow h1) h20)
  decide

theorem Visible.l_ramify {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.ramify M (s M i)) 1375 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h9 := h4.with points
    let h10 := h9.with points
    let h16 := (((((Visible.l_contains z).under h1).under h1).under Domain.obj).under Domain.obj).under Domain.obj
    let h24 := ((Domain.obj.last h3).under Domain.obj).under Domain.obj
    let h26 := h16.ap ((((((h1.last e).under h1).under Domain.obj).under Domain.obj).under Domain.obj).ap h24)
    let h27 := Domain.obj.last h9
    let h34 := (((((z.join).under h1).under h1).under Domain.obj).under Domain.obj).under Domain.obj
    let h42 := ((((h1.last h2).under Domain.obj).under Domain.obj).under Domain.obj).ap ((h34.ap h24).ap h27)
    let h48 := Domain.obj.some ((h26.ap h27).and (((h34.ap h27).ap h42).test ((Domain.obj.last h4).under Domain.obj)))
    let h50 := ((((z.set).under h1).under h1).under Domain.obj).ap (Domain.obj.abstract Domain.truth h48)
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 (Domain.obj.abstract Domain.obj h50)))
  decide

theorem Visible.l_sameAt {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.sameAt M (s M i)) 1440 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h8 := Domain.obj.last h3
    let h13 := ((((h1.last e).under h1).under Domain.obj).ap h8).test (((h1.last h2).under Domain.obj).ap h8)
    let h17 := (((z.dig).under h1).under h1).under Domain.obj
    let h23 := Domain.obj.abstract Domain.obj (h13.ite (h17.ap (Visible.nat 1 h4)) (h17.ap (Visible.nat 0 h4)))
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 h23))
  decide

theorem Visible.l_inAt {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.inAt M (s M i)) 1505 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h12 := Domain.obj.last h3
    let h13 := (((h1.last e).under h1).under Domain.obj).ap h12
    let h17 := ((h1.last h2).under Domain.obj).ap h12
    let h22 := (((z.dig).under h1).under h1).under Domain.obj
    let h24 := h22.ap (Visible.nat 1 h4)
    let h26 := h22.ap (Visible.nat 0 h4)
    let h27 := ((((((Visible.l_contains z).under h1).under h1).under Domain.obj).ap h13).ap h17).ite h24 h26
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 (Domain.obj.abstract Domain.obj h27)))
  decide

theorem Visible.l_access {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (arrows points points) (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.access M (s M i)) 1570 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := e.with (arrows points points)
    let h3 := h2.with (arrows points points)
    let h4 := h3.with points
    let h12 := Domain.obj.last h3
    let h13 := (((h1.last e).under h1).under Domain.obj).ap h12
    let h17 := ((h1.last h2).under Domain.obj).ap h12
    let h18 := (((((Visible.l_read z).under h1).under h1).under Domain.obj).ap h13).ap h17
    exact (h1.abstract (h1.arrow h1) (h1.abstract h1 (Domain.obj.abstract Domain.obj h18)))
  decide

theorem Visible.l_single {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(series (arrows (arrows points points) (arrows points points)))) e (fun M i => @Etching.Frame.single M (s M i)) 1635 := by
  apply Visible.grow
  · let h4 := Domain.obj.arrow Domain.obj
    let h8 := (Visible.l_gather z).cons ((Visible.l_unit z).cons (Visible.nil (h4.arrow h4) e))
    exact ((Visible.l_off z).cons h8)
  decide

theorem Visible.l_double {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(series (arrows (arrows points points) (arrows (arrows points points) (arrows points points))))) e (fun M i => @Etching.Frame.double M (s M i)) 1700 := by
  apply Visible.grow
  · let h2 := Domain.obj.arrow Domain.obj
    let h3 := e.with (arrows points points)
    let h4 := h3.with (arrows points points)
    let h5 := h4.with points
    let h13 := (((h2.last e).under h2).under Domain.obj).ap (((h2.last h3).under Domain.obj).ap (Domain.obj.last h4))
    let h16 := h2.arrow h2
    let h25 := (Visible.l_inAt z).cons ((Visible.l_access z).cons (Visible.nil (h2.arrow h16) e))
    let h27 := (Visible.l_ramify z).cons ((Visible.l_sameAt z).cons h25)
    let h28 := (h2.abstract h16 (h2.abstract h2 (Domain.obj.abstract Domain.obj h13))).cons h27
    exact ((Visible.l_bond z).cons h28)
  decide
end
end Census

/- CensusClock -/
namespace Census
open Classical Etching
noncomputable section
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] Visible Screen Domain Env.with algebra

theorem Visible.l_volume {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (series (arrows points points)) (constant Nat))) e (fun M i => @Etching.Frame.volume M (s M i)) 1500 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := h1.list
    let h3 := h2.arrow Domain.num
    let h4 := e.with (arrows (series (arrows points points)) (constant Nat))
    let h5 := h3.last e
    let h10 := h4.with (arrows points points)
    let h11 := h10.with (series (arrows points points))
    let h13 := (h5.under h1).under h2
    let h15 := (h1.last h4).under h2
    let h16 := h2.last h10
    let h36 := h15.ap (((((z.dig).under h3).under h1).under h2).ap (Visible.nat 0 h11))
    let h37 := ((((Visible.l_count z).under h3).under h1).under h2).ap h36
    let h43 := h13.ap ((Visible.l_tail h11 (h1.fix (by decide))).ap h16)
    let h44 := ((Visible.l_mul h11).ap (((Visible.l_pow h11).ap (Visible.nat 2 h11)).ap h37)).ap h43
    let h48 := h1.every (h2.every ((h13.ap (h15.cons h16)).test (((Visible.l_add h11).ap (h13.ap h16)).ap h44)))
    refine h3.solve (((h5.ap (Visible.nil h1 h4)).test (Visible.nat 1 h4)).and h48) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext l
      induction l using Frame.volume.induct with
      | case1 => rw [Frame.volume.eq_1]; exact a.symm
      | case2 x l ih j => rw [Frame.volume.eq_2,b,ih,j];rfl
    rintro rfl
    exact ⟨Frame.volume.eq_1 _,Frame.volume.eq_2 _⟩
  decide

theorem Visible.l_grow {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (series (arrows points points)) (series (arrows points points)))) e (fun M i => @Etching.Frame.grow M (s M i)) 2000 := by
  apply Visible.grow
  · let h1 := Domain.obj.arrow Domain.obj
    let h2 := h1.list
    let h3 := e.with (series (arrows points points))
    let h4 := h1.fix (by decide)
    let h5 := Visible.l_append h3 h4
    let h6 := h3.with points
    let h13 := h2.last e
    let h15 := (((Visible.l_volume z).under h2).under Domain.obj).ap (h13.under Domain.obj)
    let h19 := h5.ap ((Domain.obj.abstract Domain.obj ((((z.dig).under h2).under Domain.obj).ap h15)).cons h13)
    let h20 := h1.arrow h1
    let h26 := (Visible.l_map (h3.with (arrows (arrows points points) (arrows points points))) h4 h4).ap (h20.last h3)
    let h32 := (Visible.l_single z).under h2
    let h33 := ((Visible.l_flatMap h3 (h20.fix (by decide)) h4).ap (h20.abstract h2 (h26.ap (h13.under h20)))).ap h32
    let h36 := h1.arrow h20
    let h39 := h3.with (arrows (arrows points points) (arrows (arrows points points) (arrows points points)))
    let h47 := (Visible.l_map (h39.with (arrows points points)) h4 h4).ap (((h36.last h3).under h1).ap (h1.last h39))
    let h48 := h13.under h36
    let h54 := h36.abstract h2 (((Visible.l_flatMap h39 h4 h4).ap (h1.abstract h2 (h47.ap (h48.under h1)))).ap h48)
    let h58 := ((Visible.l_flatMap h3 (h36.fix (by decide)) h4).ap h54).ap ((Visible.l_double z).under h2)
    exact (h2.abstract h2 ((h5.ap (h19.ap h33)).ap h58))
  decide

theorem Visible.l_epoch {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (constant Nat) (series (arrows points points)))) e (fun M i => @Etching.Frame.epoch M (s M i)) 2150 := by
  apply Visible.grow
  · let h3 := Domain.num.arrow ((Domain.obj.arrow Domain.obj).list)
    let h4 := e.with (arrows (constant Nat) (series (arrows points points)))
    let h5 := h3.last e
    let h11 := h4.with (constant Nat)
    let h12 := h5.under Domain.num
    let h13 := Domain.num.last h4
    let h21 := (h12.ap (h13.succ)).test ((((Visible.l_grow z).under h3).under Domain.num).ap (h12.ap h13))
    let h23 := ((h5.ap (Visible.nat 0 h4)).test ((Visible.l_start z).under h3)).and (Domain.num.every h21)
    refine h3.solve h23 ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext n
      induction n with
      | zero => exact a.symm
      | succ n ih => rw [Frame.epoch.eq_2,b,ih]
    rintro rfl
    exact ⟨Frame.epoch.eq_1 _,Frame.epoch.eq_2 _⟩
  decide

theorem Visible.l_tick {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(arrows (constant Nat) (constant Nat))) e (fun M i => @Etching.Frame.tick M (s M i)) 2300 := by
  apply Visible.grow
  · let h1 := Domain.num.arrow Domain.num
    let h2 := e.with (arrows (constant Nat) (constant Nat))
    let h3 := h1.last e
    let h4 := Visible.nat 0 h2
    let h7 := h2.with (constant Nat)
    let h8 := h3.under Domain.num
    let h9 := Domain.num.last h2
    let h19 := (((Visible.l_epoch z).under h1).under Domain.num).ap (h8.ap h9)
    let h22 := Domain.num.every ((h8.ap (h9.succ)).test ((((Visible.l_volume z).under h1).under Domain.num).ap h19))
    refine h1.solve (((h3.ap h4).test h4).and h22) ?_
    intro M i f
    dsimp only
    constructor
    · rintro ⟨a,b⟩
      funext n
      induction n with
      | zero => exact a.symm
      | succ n ih => rw [Frame.tick.eq_2,b,ih]
    rintro rfl
    exact ⟨Frame.tick.eq_1 _,Frame.tick.eq_2 _⟩
  decide

theorem Visible.l_focus {I : Sorts.{u}} {e : Env I} {s : ∀ M, I M → Frame M} (z : Coordinates e s) :
    Visible (F:=(constant Nat)) e (fun M i => @Etching.focus M (s M i)) 2400 := by
  apply Visible.grow
  · let h1 := Visible.l_tick z
    exact (h1.ap (h1.ap (h1.ap (Visible.nat 64 e))))
  decide

theorem Visible.l_reaches {I : Sorts.{u}} (e : Env I) :
    Visible (F:=(arrows (constant Nat) (constant Prop))) e (fun M _ => @Etching.reaches M) 2550 := by
  apply Visible.grow
  · let h1 := e.with (constant Nat)
    let h2 := Domain.num.arrow Domain.obj
    let h3 := h1.with (arrows (constant Nat) points)
    let h4 := Domain.fam.arrow Domain.obj
    let h5 := h3.with (arrows (constant Type) points)
    let h6 := Domain.element.arrow Domain.obj
    let h7 := h5.with (arrows (constant Element) points)
    let h9 := Domain.obj.arrow (Domain.obj.arrow Domain.obj)
    let h10 := h7.with (arrows points (arrows points points))
    let h12 := (Domain.obj.arrow Domain.truth).arrow Domain.obj
    let h13 := h10.with (arrows (arrows points (constant Prop)) points)
    let h19 := ((((h2.last h1).under h4).under h6).under h9).under h12
    let h24 := (((h4.last h3).under h6).under h9).under h12
    let h28 := ((h6.last h5).under h9).under h12
    let h31 := (h9.last h7).under h12
    let h33 := h12.last h10
    let h54 := (((((Domain.num.last e).under h2).under h4).under h6).under h9).under h12
    let h55 := (Visible.l_focus (Coordinates.pack h19 h24 h28 h31 h33 (by decide))).test h54
    let h56 := ((((((Visible.l_generated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h55
    let h57 := ((((((Visible.l_separated h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h56
    let h60 := h9.some (h12.some (((((((Visible.l_grades h13).ap h19).ap h24).ap h28).ap h31).ap h33).and h57))
    exact (Domain.num.abstract Domain.truth (h2.some (h4.some (h6.some h60))))
  decide
end
end Census

/- CensusAchieved -/
namespace Census
open Etching
noncomputable section

def experiment (M : Type 2) (z : Tape) := ∃ n, reaches M n ∧ paired n z

theorem testFits : Screen empty experiment 2560 := by
  let e := empty.with (constant Nat)
  let v := e.with (constant Nat)
  have n := Domain.num.last empty
  have i := Domain.num.last e
  have h := (Visible.l_reaches e).ap n
  have b := ((Visible.l_lt v).ap i).ap (n.under Domain.num)
  have d := ((Visible.l_mul v).ap (Visible.nat 2 v)).ap i
  have g := Domain.num.some (b.and (d.bit.and d.succ.bit))
  exact (Domain.num.some (h.and g)).screen.grow (by decide)
open Kinetic

theorem response : panel (paired (pulse (pulse capacitor))) := by
  obtain ⟨q,t,w⟩ := testFits
  refine ⟨q,climb t (by decide),?_⟩
  funext z
  apply propext
  change paired _ z ↔ ∃ M, q M (empty.tape M z) (empty.line M z)
  simp only [w,experiment]
  constructor
  · intro a
    obtain ⟨M,b⟩ := (identifies _).mpr rfl
    exact ⟨M,_,b,a⟩
  rintro ⟨M,n,u,a⟩
  rw [(identifies n).mp ⟨M,u⟩]
  exact a

theorem exactCapacity :
    shattered panel capacity ∧ ∀ n, shattered panel n → n ≤ capacity :=
  attained finitePanel (completeSample response)

theorem containsClock : pulse (pulse capacitor) ≤ capacity :=
  dimensionAtLeast finitePanel response
end
end Census

/- CensusRate -/
namespace TreeColors
noncomputable section
namespace Summit
open ArrowRows PlotScale

def climbRow (a : Rate) (x : Nat) := repeatOp (step (count a)) x x

def rank93 := climbRow rank92

theorem rowDoubles (a : Rate) {x} (h : 256 ≤ x) : 2*x < step (count a) x := by
  have g := (Altitude.regular (a x)).1 x (by omega)
  have c : 1 ≤ count a x := by change 1 ≤ Altitude.scale (a x) x; omega
  have p : x*x ≤ unit x := levels (by omega) (Nat.zero_le _) x
  have m := Nat.mul_le_mul_right x (by omega : 3 ≤ x)
  have e : unit x ≤ step (count a) x := reps ⟨h,Nat.le_refl _⟩ c
  omega
end Summit
end
end TreeColors

/- CensusLights -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
section
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.uniformStage : Built (TreeColors.ArrowRows.step (TreeColors.Summit.count (fun n => TreeColors.Altitude.scale (2^TreeColors.Parcels.run n) n))) (10^109) := by
  apply Built.grow
  · let h3 := Area.nat.localize (fun _ : Unit => digit 0)
    let h4 := h3.here
    let h10 := (Built.sim_Parcels_run.localize h3.plus).call h4
    let h11 := ((Built.power.localize h3.plus).call (Live.nat 2 h3.plus)).call h10
    let h14 := h3.lam (((Built.sim_Altitude_scale.localize h3.plus).call h11).call h4)
    let h15 := (Built.sim_Summit_count.localize (fun _ : Unit => digit 0)).call h14
    exact Live.close ((Built.sim_ArrowRows_step.localize (fun _ : Unit => digit 0)).call h15)
  decide
end
open TreeColors ArrowRows Summit
attribute [local irreducible] Summit.count Summit.rank92 Altitude.scale
    Parcels.run heat TreeColors.repeatOp PlotScale.unit

theorem lights {z n} (h : Built (α:=Nat) z n) : 2^z < heat n := by
  exact Trace.lamp (k:=z) (n:=n) h

theorem litNat (x : Nat) : Built x x := Routed.nat x _

theorem lowerBulbs (x) (h : 256 ≤ x) :
    2^(ArrowRows.step (Summit.count rank92) x) < heat (10^110 + x) := by
  have t := lights (Built.uniformStage.ap (litNat x))
  have w : fits x x := ⟨h,Nat.le_refl _⟩
  have a := Nat.pow_le_pow_right (n:=2) (by decide) (reps w (row92 w))
  exact Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le t (later (by omega)))

theorem upperBulbs (d x : Nat) :
    2^(ArrowRows.step (Altitude.scale d) x) < heat (10^110 + d + x) := by
  have t := lights ((Built.sim_ArrowRows_step.ap
    (Built.sim_Altitude_scale.ap (litNat d))).ap (litNat x))

  exact Nat.lt_of_lt_of_le t (later (by omega))
end
end Kinetic

/- CensusWindow -/
namespace Kinetic
noncomputable section
open TreeColors

set_option exponentiation.threshold 600 in
theorem baseline {k} (w : 4 ≤ k) : 10^110 ≤ pulse k := by
  have a := Nat.le_trans (by decide : 10^110 ≤ 2^450)
    (Nat.pow_le_pow_right (n:=2) (by decide) (by decide : 450 ≤ 2^64))
  exact Nat.le_trans a (Nat.le_trans (Nat.le_of_lt energy) (charged w))

theorem triples {k} (w : 4 ≤ k) : 3 * pulse k < pulse (k+1) := by
  have b := baseline w
  have h : 4 ≤ pulse k := Nat.le_trans (by decide) b
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (by decide) h))
    (squareBound _ h)) (gain k)

theorem window {k d x} (hk : 4 ≤ k) (hd : d ≤ pulse k) (hx : x ≤ pulse k) :
    heat (10^110 + d + x) ≤ pulse (k+2) := by
  apply later (m:=pulse (k+1))
  have b := baseline hk
  have t := triples hk
  omega
end
end Kinetic

/- CensusBound -/
namespace TreeColors
noncomputable section
namespace Summit
open ArrowRows
attribute [local irreducible] count rank92 ArrowRows.step repeatOp PlotScale.unit
    Kinetic.pulse Kinetic.heat Kinetic.capacitor

theorem affordableRow {x k} (w : fits x (Kinetic.pulse k)) (hk : 4 ≤ k) :
    fits (step (count rank92) x) (Kinetic.pulse (k+2)) := by
  have d := rowDoubles rank92 w.1
  have h := w.1
  have t := Kinetic.lowerBulbs x h
  have s := Kinetic.window hk (Nat.zero_le _) w.2
  exact ⟨by omega,Nat.le_trans (Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self t)) s⟩

theorem manyRows {x} (w : fits x (Kinetic.pulse 64)) (i : Nat) :
    fits (repeatOp (step (count rank92)) i x) (Kinetic.pulse (64+2*i)) := by
  induction i with
  | zero =>
    rw [repeatOp]
    exact w
  | succ i ih =>
    rw [repeatOp,Nat.mul_succ,← Nat.add_assoc]
    exact affordableRow ih (by omega)

theorem boundedClock {x} (w : fits x (Kinetic.pulse 64)) :
    64+2*x+2 ≤ Kinetic.pulse (Kinetic.pulse 64) := by
  have e := Kinetic.triples (k:=64) (by decide)
  have a := w.1
  have b := w.2
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) e)) (Kinetic.charged (by omega))

theorem measured {x} (w : fits x (Kinetic.pulse 64)) :
    2^(step (count rank93) x) < Kinetic.pulse (Kinetic.pulse (Kinetic.pulse 64)) := by
  have r : rank93 x ≤ Kinetic.pulse (64+2*x) := (manyRows w x).2
  have b := Nat.le_trans w.2 (Kinetic.charged (Nat.le_add_right 64 (2*x)))
  have e := Kinetic.window (by omega) r b
  have t := Kinetic.upperBulbs (rank93 x) x
  have u := Nat.lt_of_lt_of_le t (Nat.le_trans e (Kinetic.charged (boundedClock w)))
  unfold step at u ⊢
  rw [count]
  exact u
end Summit
end
end TreeColors

/- CensusVictory -/
namespace TreeColors
noncomputable section
open ArrowRows

theorem ninetyThirdScreen : Census.Screen Census.empty Census.experiment 2560 :=
  Census.testFits

theorem ninetyThirdSample :
    Census.panel (Census.paired (Kinetic.pulse (Kinetic.pulse ninetySecondEntry))) :=
  Census.response

theorem ninetyThirdExact :
    Census.shattered Census.panel ninetyThirdEntry ∧
    ∀ n, Census.shattered Census.panel n → n ≤ ninetyThirdEntry :=
  Census.exactCapacity

theorem ninetyThirdClock :
    Kinetic.pulse (Kinetic.pulse ninetySecondEntry) ≤ ninetyThirdEntry :=
  Census.containsClock

theorem ninetyThirdBound {x} (w : fits x ninetySecondEntry) :
    2^(step (Summit.count Summit.rank93) x) < ninetyThirdEntry :=
  Nat.lt_of_lt_of_le (Summit.measured w) ninetyThirdClock

theorem Summit.transfer93 {x} (w : fits x ninetySecondEntry) :
    fits (step (count rank93) x) ninetyThirdEntry ∧
    step (count rank93) x < ninetyThirdEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (ninetyThirdBound w)
  have v := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank93 w.1)
  exact ⟨⟨Nat.le_of_lt v,Nat.le_of_lt u⟩,u⟩
namespace PlotScale

theorem ninetyThirdJump :
    repeatOp unit (Summit.count Summit.rank93 ninetySecondEntry) ninetySecondEntry < ninetyThirdEntry :=
  (Summit.transfer93 ⟨ninetySecondLarge,Nat.le_refl _⟩).2
end PlotScale

theorem ninetyThirdWins : ninetySecondEntry < ninetyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) ninetySecondLarge))
    (Fresh.single ninetySecondLarge PlotScale.ninetyThirdJump)

theorem ninetyThirdLarge : 256 ≤ ninetyThirdEntry :=
  Nat.le_trans ninetySecondLarge (Nat.le_of_lt ninetyThirdWins)
end
end TreeColors
