import Combinators


/- KineticWires -/
namespace Kinetic
open Classical
noncomputable section

inductive Raw : Type 2
  | digit (n : Nat)
  | label (A : Type)
  | token (A : Type) (a : A)
  | joint (x y : Raw)
  | bank (I : Type 1) (w : I → Raw)

def matchRaw : Raw → Raw → Prop
  | .digit n, .digit m => n = m
  | .label A, .label B => A = B
  | .token A a, .token B b => A = B ∧ HEq a b
  | .joint a b, .joint x y => matchRaw a x ∧ matchRaw b y
  | .bank _ f, .bank _ g =>
      (∀ i, ∃ j, matchRaw (f i) (g j)) ∧ (∀ j, ∃ i, matchRaw (f i) (g j))
  | _, _ => False

theorem reflexive (x) : matchRaw x x := by
  induction x with
  | bank _ f ih => exact ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩
  | joint _ _ h k => exact ⟨h,k⟩
  | token A a => exact ⟨rfl,HEq.rfl⟩
  | _ => exact rfl

theorem flip {x y} (p : matchRaw x y) : matchRaw y x := by
  induction x generalizing y with
  | bank _ f ih =>
    cases y <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨fun j => by obtain ⟨i,h⟩ := p.2 j; exact ⟨i,ih i h⟩,
           fun i => by obtain ⟨j,h⟩ := p.1 i; exact ⟨j,ih i h⟩⟩
  | joint _ _ a b =>
    cases y <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨a p.1, b p.2⟩
  | token A x =>
    cases y <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨p.1.symm,p.2.symm⟩
  | _ => cases y <;> simp only [matchRaw] at * <;> first | contradiction | exact p.symm

theorem chain {x y z} (p : matchRaw x y) (q : matchRaw y z) : matchRaw x z := by
  induction x generalizing y z with
  | bank _ f ih =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> try contradiction
    constructor
    · intro i
      obtain ⟨j,a⟩ := p.1 i
      obtain ⟨k,b⟩ := q.1 j
      exact ⟨k,ih i a b⟩
    intro k
    obtain ⟨j,b⟩ := q.2 k
    obtain ⟨i,a⟩ := p.2 j
    exact ⟨i,ih i a b⟩
  | joint _ _ a b =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨a p.1 q.1,b p.2 q.2⟩
  | token A x =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> try contradiction
    exact ⟨p.1.trans q.1,p.2.trans q.2⟩
  | _ =>
    cases y <;> simp only [matchRaw] at p <;> try contradiction
    cases z <;> simp only [matchRaw] at * <;> first | contradiction | exact p.trans q

def wires : Setoid Raw := ⟨matchRaw,reflexive,flip,chain⟩

def Signal := Quotient wires

def make (x : Raw) : Signal := Quotient.mk wires x

theorem haveRep (v : Signal) : ∃ a, make a = v :=
  Quotient.inductionOn v (fun a => ⟨a,rfl⟩)

def rep (v : Signal) := choose (haveRep v)

theorem showRep (v : Signal) : make (rep v) = v := choose_spec (haveRep v)

theorem same {a b} : make a = make b ↔ matchRaw a b :=
  ⟨fun h => @Quotient.exact _ wires _ _ h,fun h => @Quotient.sound _ wires _ _ h⟩

def digit (n : Nat) := make (.digit n)

def tag (A : Type) := make (.label A)

def token (A : Type) (a : A) := make (.token A a)

def pair (x y) := make (.joint (rep x) (rep y))

def bank {I : Type 1} (g : I → Signal) : Signal :=
  make (.bank I (fun i => rep (g i)))

theorem digitEq {a b} : digit a = digit b ↔ a = b :=
  same

theorem tagEq {a b} : tag a = tag b ↔ a = b :=
  same

theorem tokenEq {A} {a b : A} : token A a = token A b ↔ a = b :=
  ⟨fun h => eq_of_heq ((show A = A ∧ HEq a b from same.mp h).2), fun h => h ▸ rfl⟩

theorem pairEq {x y z w} : pair x y = pair z w ↔ x = z ∧ y = w := by
  unfold pair
  rw [same,matchRaw,← same,← same,showRep,showRep,showRep,showRep]

theorem bankEq {I J : Type 1} {f : I → Signal} {g : J → Signal} :
    bank f = bank g ↔ (∀ i, ∃ j, f i = g j) ∧ (∀ j, ∃ i, f i = g j) := by
  unfold bank
  rw [same,matchRaw]
  simp only [← same,showRep]
end
end Kinetic

/- KineticFields -/
namespace Kinetic
open Classical
noncomputable section

def has (s x : Signal) : Prop :=
  ∃ (I : Type 1) (g : I → Signal), s = bank g ∧ ∃ i, g i = x

theorem inBank {I : Type 1} (f : I → Signal) (x) : has (bank f) x ↔ ∃ i, f i = x := by
  constructor
  · rintro ⟨J,g,e,j,rfl⟩
    exact (bankEq.mp e).2 j
  exact fun a => ⟨_,f,rfl,a⟩

def port (P : Signal → Prop) : Signal :=
  if h : ∃ (I : Type 1) (f : I → Signal), ∀ s, P s ↔ ∃ i, f i = s then
    bank (choose (choose_spec h)) else digit 0

theorem portOn {I : Type 1} {P : Signal → Prop} {f : I → Signal}
    (a : ∀ s, P s ↔ ∃ i, f i = s) : port P = bank f := by
  have z : ∃ (J : Type 1) (g : J → Signal), ∀ s, P s ↔ ∃ j, g j = s :=
    ⟨I,f,a⟩
  rw [port,dite_eq_left z,bankEq]
  have q := choose_spec (choose_spec z)
  constructor
  · intro i
    obtain ⟨j,u⟩ := (a _).mp ((q _).mpr ⟨i,rfl⟩)
    exact ⟨j,u.symm⟩
  intro i
  exact (q _).mp ((a _).mpr ⟨i,rfl⟩)

theorem portHas {I : Type 1} {P : Signal → Prop} {f : I → Signal}
    (a : ∀ s, P s ↔ ∃ i, f i = s) (s : Signal) : has (port P) s ↔ P s := by
  rw [portOn a, inBank,a]

def takeOne (P : Signal → Prop) : Signal :=
  if h : ∃ s, P s ∧ ∀ t, P t → s = t then choose h else digit 0

theorem unique {P : Signal → Prop} {v : Signal}
    (a : ∀ x, P x ↔ v = x) : takeOne P = v := by
  have h : ∃ s, P s ∧ ∀ t, P t → s = t :=
    ⟨v,(a v).mpr rfl,fun t => (a t).mp⟩
  rw [takeOne,dite_eq_left h]
  exact (choose_spec h).2 _ ((a v).mpr rfl)

def left (w : Signal) := takeOne fun x => ∃ y, w = pair x y

def right (w : Signal) := takeOne fun y => ∃ x, w = pair x y

def look (s x : Signal) := takeOne fun y => has s (pair x y)

def value (s : Signal) := if h : ∃ n, digit n = s then choose h else 0

theorem leftPair (x y) : left (pair x y) = x :=
  unique fun _ => ⟨fun ⟨_,t⟩ => (pairEq.mp t).1,fun t => ⟨y, pairEq.mpr ⟨t,rfl⟩⟩⟩

theorem rightPair (x y) : right (pair x y) = y :=
  unique fun _ => ⟨fun ⟨_,t⟩ => (pairEq.mp t).2,fun t => ⟨x,pairEq.mpr ⟨rfl,t⟩⟩⟩

theorem valueDigit (n) : value (digit n) = n := by
  have t : ∃ m, digit m = digit n := ⟨n,rfl⟩
  rw [value,dite_eq_left t]
  exact digitEq.mp (choose_spec t)

def flag (p : Prop) : Signal := if p then digit 1 else digit 0

def on (s : Signal) : Prop := s = digit 1

theorem onFlag (p) : on (flag p) ↔ p := by
  unfold on flag
  split
  · simp [*]
  simp [digitEq, *]

theorem flagEq {p q} : flag p = flag q ↔ p = q := by
  constructor
  · intro h
    exact propext (by rw [← onFlag p,h,onFlag])
  exact fun h => h ▸ rfl

def tensor (f : Signal → Signal) (s : Signal) :=
  port (fun w => ∃ x, has s x ∧ pair x (f x) = w)
end
end Kinetic

/- KineticLine -/
namespace Kinetic
open Classical
noncomputable section

def tokens (s : Signal) :=
  port fun w => ∃ (A : Type) (a : A), tag A = s ∧ token A a = w

def numbers := bank (fun i : ULift.{1} Nat => digit i.down)

def labels := bank (fun A : Type => tag A)

abbrev Channel := Signal → Signal

abbrev Line := List Channel

def inverter (f : Channel) : Channel :=
  fun x => flag (¬ on (f x))

def collect (f : Channel) : Channel :=
  fun x => port (fun y => on (f (pair x y)))

def parallel (f g : Channel) : Channel :=
  fun x => tensor (fun y => g (pair x y)) (f x)

def contact (f g : Channel) : Channel :=
  fun x => pair (f x) (g x)

def through (f g : Channel) : Channel :=
  fun x => f (g x)

def compareAt (f g : Channel) : Channel :=
  fun x => flag (f x = g x)

def inside (f g : Channel) : Channel :=
  fun x => flag (has (f x) (g x))

def decodeAt (f g : Channel) : Channel :=
  fun x => look (f x) (g x)

def isolate (f : Channel) : Channel :=
  fun x => takeOne (has (f x))

def step (x : Signal) := digit (value x + 1)

def starts : Line :=
  [id,left,right,step,tokens,fun _ => digit 0,fun _ => numbers,fun _ => labels]

def unary : List (Channel → Channel) :=
  [inverter,collect,isolate]

def binary : List (Channel → Channel → Channel) :=
  [contact,through,parallel,compareAt,inside,decodeAt]

def lamps (f : Channel) := value (f (digit 0))

def active (f : Channel) := 2 ^ lamps f

def total : Line → Nat
  | [] => 1
  | f :: l => total l + active f * total l.tail
termination_by l => l.length
decreasing_by all_goals simp <;> omega

def spawn (l : Line) : Line :=
  (fun _ => digit (total l)) :: l ++
  unary.flatMap (fun u => l.map u) ++
  binary.flatMap (fun b => l.flatMap (fun f => l.map (b f)))

def row : Nat → Line
  | 0 => starts
  | n+1 => spawn (row n)

def heat (t : Nat) := total (row t)

/-- Generations run on a clock driven by the line's own configuration count. -/
def pulse : Nat → Nat
  | 0 => 0
  | k+1 => heat (pulse k)

def capacitor : Nat := pulse 64
end
end Kinetic

/- ColorKinetic -/
namespace TreeColors

/-- The exclusion count at the sixty-fourth feedback pulse. -/
noncomputable def ninetySecondEntry : Nat := Kinetic.capacitor
end TreeColors

/- KineticCounting -/
namespace Kinetic
noncomputable section

abbrev Pattern := List Nat

def pad : Line → Pattern → Pattern
  | [], v => v
  | _ :: _, v => 0 :: v

def arrangements : Line → List Pattern
  | [] => [[]]
  | f :: l =>
    ((arrangements l).map (0 :: ·)) ++
      (List.range (active f)).flatMap (fun b =>
        (arrangements l.tail).map (fun w => (b+1) :: pad l w))
termination_by l => l.length
decreasing_by all_goals simp <;> omega

theorem listSize {α β : Type} (l : List α) (f : α → List β)
    (n) (e : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons,List.length_append,e,ih,List.length_cons,Nat.succ_mul];omega

theorem exactCount (l) : (arrangements l).length = total l := by
  cases l with
  | nil => rw [arrangements,total];rfl
  | cons f l =>
    rw [arrangements,total,List.length_append,List.length_map,exactCount l,
      listSize _ _ (total l.tail) (fun _ => by rw [List.length_map,exactCount l.tail]),List.length_range]
termination_by l.length
decreasing_by all_goals simp <;> omega

theorem uniqueRows {l : List α} (u : l.Nodup) (f : α → β)
    (v : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} d h => d (v a b h)) u

theorem distinct (l) : (arrangements l).Nodup := by
  cases l with
  | nil => simp [arrangements]
  | cons f l =>
    rw [arrangements,List.nodup_append]
    refine ⟨uniqueRows (distinct l) _ (fun _ _ e => (List.cons.inj e).2),?_,?_⟩
    · rw [List.Nodup,List.pairwise_flatMap]
      constructor
      · intro a _
        apply uniqueRows (distinct l.tail)
        intro x y e
        have q := (List.cons.inj e).2
        cases l <;> simp [pad] at q <;> exact q
      apply List.Pairwise.imp _ List.nodup_range
      intro i j d x h y w
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp w
      exact fun t => d (Nat.succ.inj (List.cons.inj t).1)
    intro x h y w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,s⟩ := List.mem_flatMap.mp w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp s
    simp
termination_by l.length
decreasing_by all_goals simp <;> omega
end
end Kinetic

/- KineticEnergy -/
namespace Kinetic
open Classical
noncomputable section

theorem positive (l) : 0 < total l := by
  induction l with
  | nil => rw [total];decide
  | cons a l ih => rw [total]; exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem weight {l f} (h : f ∈ l) : active f < total l := by
  induction l with
  | nil => simp at h
  | cons g l ih =>
    rw [total]
    rcases List.mem_cons.mp h with e|q
    · subst f
      have p := Nat.mul_le_mul_left (active g) (positive l.tail)
      rw [Nat.mul_one] at p
      have t := positive l
      omega
    exact Nat.lt_of_lt_of_le (ih q) (Nat.le_add_right _ _)

theorem minimumStates (l) : l.length < total l := by
  induction l with
  | nil => exact positive _
  | cons g l ih =>
    rw [total,List.length_cons]
    have p : 0 < active g := Nat.pow_pos (by decide)
    have q := Nat.mul_pos p (positive l.tail)
    omega

theorem retain {x l} (w : x ∈ l) : x ∈ spawn l := by
  unfold spawn
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ w))

theorem survives {x n m} (b : n ≤ m) (w : x ∈ row n) : x ∈ row m := by
  induction b with
  | refl => exact w
  | step _ ih => exact retain ih

theorem feedback (n) : 2 ^ heat n < heat (n+1) := by
  have h : (fun _ => digit (heat n)) ∈ row (n+1) := by
    rw [row,spawn]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have a := weight h
  unfold active lamps at a
  rw [valueDigit] at a
  exact a

theorem hot (n) : n < heat n := by
  induction n with
  | zero => exact positive _
  | succ n ih => exact Nat.lt_trans (Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self) (feedback n)

theorem later {n m} (e : n ≤ m) : heat n ≤ heat m := by
  induction e with
  | refl => exact Nat.le_refl _
  | step e ih => exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self (feedback _)))

theorem clock (k) : pulse k < pulse (k+1) := hot (pulse k)

theorem charged {k n} (h : k ≤ n) : pulse k ≤ pulse n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (clock _))

theorem gain (k) : 2 ^ pulse k < pulse (k+1) := by
  cases k with
  | zero => exact Nat.lt_trans (by change 1 < 8;decide) (minimumStates starts)
  | succ k =>
    exact Nat.lt_of_lt_of_le (feedback (pulse k)) (later (clock k))

theorem energy : 2^(2^64) < pulse 4 := by
  have a : 8 < pulse 1 := minimumStates starts
  have b : 64 < pulse 2 :=
    Nat.lt_trans (by decide : 64 < 2^8) (Nat.lt_trans (Nat.pow_lt_pow_right (by decide) a) (gain 1))
  have c := Nat.lt_trans (Nat.pow_lt_pow_right (a:=2) (by decide) b) (gain 2)
  have d := Nat.lt_trans (Nat.pow_lt_pow_right (a:=2) (by decide) c) (gain 3)
  exact d
end
end Kinetic

/- KineticTrace -/
namespace Kinetic
noncomputable section
universe u v

def Trace {ι : Sort u} (e x : ι → Signal) (n : Nat) :=
  ∃ f ∈ row n, ∀ i, f (e i) = x i

def Tells {ι : Sort u} (e : ι → Signal) (p : ι → Prop) (n : Nat) :=
  Trace e (fun i => flag (p i)) n
variable {ι : Sort u} {e x y z : ι → Signal} {n m : Nat}

theorem Trace.grow (h : Trace e x n) (w : n ≤ m) : Trace e x m := by
  obtain ⟨f,h,b⟩ := h
  exact ⟨f,survives w h,b⟩

theorem Trace.eq (h : Trace e x n) (a : ∀ i, x i = y i) : Trace e y n := by
  rw [← funext a]
  exact h

theorem Trace.pull {ι' : Sort v} (h : Trace e x n) (u : ι' → ι) :
    Trace (fun j => e (u j)) (fun j => x (u j)) n := by
  obtain ⟨f,h,b⟩ := h
  exact ⟨f,h,fun j => b _⟩

theorem Trace.source (e : ι → Signal) : Trace e e 0 := ⟨id, List.mem_cons_self, fun _ => rfl⟩

theorem joinWire {a b : Channel} {H : Channel → Channel → Channel}
    (z : H ∈ binary) (f : a ∈ row n) (g : b ∈ row m) :
    H a b ∈ row (n+m+1) := by
  rw [row,spawn]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,z,List.mem_flatMap.mpr
    ⟨a,survives (Nat.le_add_right _ _) f,List.mem_map.mpr ⟨b,?_,rfl⟩⟩⟩)
  exact survives (Nat.le_add_left _ _) g

theorem liftWire {a : Channel} {H : Channel → Channel} (z : H ∈ unary)
    (f : a ∈ row n) : H a ∈ row (n+1) := by
  rw [row,spawn]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,z,List.mem_map.mpr ⟨_,f,rfl⟩⟩))

theorem Trace.after (h : Trace e x n) (g : Trace x y m) : Trace e y (m+n+1) := by
  obtain ⟨a,r,p⟩ := h
  obtain ⟨b,s,q⟩ := g
  refine ⟨_,joinWire (H:=through) (by simp [binary]) s r,fun i => ?_⟩
  rw [through,p,q]

theorem Trace.orig {f} (a : f ∈ starts) (e : ι → Signal) :
    Trace e (fun i => f (e i)) 0 := ⟨f,a,fun _ => rfl⟩

theorem Trace.zero (e : ι → Signal) : Trace e (fun _ => digit 0) 0 :=
  Trace.orig (f:=fun _ => digit 0) (by simp [starts]) e

theorem Trace.one (e : ι → Signal) : Trace e (fun _ => digit 1) 1 :=
  ((Trace.zero e).after (Trace.orig (f:=step) (by simp [starts]) _)).eq
    (fun _ => by rw [step,valueDigit])

theorem Trace.l (h : Trace e x n) : Trace e (fun i => left (x i)) (n+1) :=
  (h.after (Trace.orig (f:=left) (by simp [starts]) _)).grow (by omega)

theorem Trace.r (h : Trace e x n) : Trace e (fun i => right (x i)) (n+1) :=
  (h.after (Trace.orig (f:=right) (by simp [starts]) _)).grow (by omega)

theorem Trace.prev {a : ι → Signal} (h : Trace e x n) :
    Trace (fun i => pair (e i) (a i)) x (n+2) :=
  ((Trace.source _).l.eq (fun i => leftPair (e i) (a i))).after h

theorem Trace.top {a : ι → Signal} :
    Trace (fun i => pair (e i) (a i)) a 1 :=
  (Trace.source _).r.eq (fun i => rightPair (e i) (a i))

theorem Trace.pair (a : Trace e x n) (b : Trace e y m) :
    Trace e (fun i => Kinetic.pair (x i) (y i)) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=contact) (by simp [binary]) d w,fun i => by rw [contact,u,v]⟩

theorem Trace.observe (a : Trace e x n) (b : Trace e y m) :
    Trace e (fun i => look (x i) (y i)) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=decodeAt) (by simp [binary]) d w,fun i => by rw [decodeAt,u,v]⟩

theorem Trace.measure (a : Trace e x n) (b : Trace e y m) :
    Tells e (fun i => x i = y i) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=compareAt) (by simp [binary]) d w,fun i => by rw [compareAt,u,v]⟩

theorem Trace.inside (a : Trace e x n) (b : Trace e y m) :
    Tells e (fun i => has (x i) (y i)) (n+m+1) := by
  obtain ⟨f,d,u⟩ := a
  obtain ⟨g,w,v⟩ := b
  exact ⟨_,joinWire (H:=Kinetic.inside) (by simp [binary]) d w,fun i => by rw [Kinetic.inside,u,v]⟩

theorem Trace.only (a : Trace e x n) : Trace e (fun i => takeOne (has (x i))) (n+1) := by
  obtain ⟨f,d,u⟩ := a
  exact ⟨_,liftWire (H:=isolate) (by simp [unary]) d,fun i => by rw [isolate,u]⟩

theorem Trace.lamp {k} (a : Trace (fun _ : Unit => digit 0) (fun _ => digit k) n) :
    2^k < heat n := by
  obtain ⟨f,d,u⟩ := a
  have r := weight d
  unfold active lamps at r
  rw [u (),valueDigit] at r
  exact r
end
end Kinetic

/- KineticObserve -/
namespace Kinetic
open Classical
noncomputable section
universe u v
variable {ι : Sort u} {e : ι → Signal} {p q : ι → Prop} {n m : Nat}

theorem Tells.lit (a : Tells e p n) : Trace e (fun i => flag (p i)) n := a

theorem Tells.grow (h : Tells e p n) (w : n ≤ m) : Tells e p m := h.lit.grow w

theorem Tells.iff (a : Tells e p n) (b : ∀ i, p i ↔ q i) : Tells e q n :=
  a.lit.eq (fun i => congrArg _ (propext (b i)))

theorem Tells.neg (a : Tells e p n) : Tells e (fun i => ¬p i) (n+1) := by
  obtain ⟨f,d,u⟩ := a
  exact ⟨_,liftWire (H:=inverter) (by simp [unary]) d,fun i => by rw [inverter,u,onFlag]⟩

theorem Tells.both (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i ∧ q i) (n+m+5) := by
  apply ((a.lit.pair b.lit).measure ((Trace.one e).pair (Trace.one e))).iff
  intro i
  rw [pairEq]
  exact and_congr (onFlag _) (onFlag _)

theorem Tells.any (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i ∨ q i) (n+m+8) :=
  ((a.neg.both b.neg).neg.iff (fun _ => by grind)).grow (by omega)

theorem Tells.ifThen (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i → q i) (n+m+9) :=
  (a.neg.any b).iff (fun _ => by grind) |>.grow (by omega)

theorem Tells.equiv (a : Tells e p n) (b : Tells e q m) :
    Tells e (fun i => p i ↔ q i) (n+m+1) :=
  (a.lit.measure b.lit).iff (fun _ => by rw [flagEq,eq_iff_iff])

theorem Tells.yes (e : ι → Signal) : Tells e (fun _ => True) 1 :=
  ((Trace.source e).measure (Trace.source e)).iff (fun _ => by simp)

theorem Tells.no (e : ι → Signal) : Tells e (fun _ => False) 2 :=
  (Tells.yes e).neg.iff (fun _ => by simp)

def vacant := bank (fun a : ULift.{1} Empty => nomatch a.down)

theorem noPort (P : Signal → Prop) : port P = vacant ↔ ¬ ∃ y, P y := by
  constructor
  · intro h
    unfold port at h
    split at h
    · rename_i a
      rintro ⟨y,q⟩
      obtain ⟨i,rfl⟩ := (choose_spec (choose_spec a) y).mp q
      obtain ⟨j,_⟩ := (bankEq.mp h).1 i
      exact nomatch j.down
    exact False.elim (show False from same.mp h)
  intro a
  apply portOn
  exact fun s => ⟨fun h => False.elim (a ⟨s,h⟩),fun ⟨i,_⟩ => nomatch i.down⟩

abbrev extend (e : ι → Signal) (a : PSigma (fun _ : ι => Signal)) :=
  pair (e a.1) a.2

theorem Tells.port {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n) :
    Trace e (fun i => Kinetic.port (P i)) (n+1) := by
  obtain ⟨f,d,u⟩ := a
  refine ⟨_,liftWire (H:=collect) (by simp [unary]) d,?_⟩
  intro i
  unfold collect
  apply congrArg Kinetic.port
  funext y
  exact propext (by rw [u ⟨i,y⟩,onFlag])

theorem Trace.blank (e : ι → Signal) : Trace e (fun _ => vacant) 3 :=
  (Tells.port (P:=fun _ _ => False) (Tells.no (extend e))).eq
    (fun _ => (noPort _).mpr (by simp))

theorem Tells.somewhere {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n) :
    Tells e (fun i => ∃ y, P i y) (n+6) :=
  ((Tells.port a).measure (Trace.blank e)).neg.iff (fun _ => by rw [noPort,not_not])

theorem Tells.throughout {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n) :
    Tells e (fun i => ∀ y, P i y) (n+8) :=
  (Tells.somewhere (P:=fun i x => ¬ P i x) a.neg).neg.iff (fun _ => by simp)
end
end Kinetic

/- KineticCodes -/
namespace Kinetic
open Classical
noncomputable section
universe u v w

class Sized (α : Sort u) where
  index : Type 1
  get : index → α
  covers : ∀ x : α, ∃ i, get i = x

instance (α : Type 1) : Sized α := ⟨α,id,fun x => ⟨x,rfl⟩⟩

instance (α : Type) : Sized α :=
  ⟨ULift.{1} α,ULift.down,fun x => ⟨ULift.up x,rfl⟩⟩

theorem showsRange {α : Sort u} [Sized α] (f : α → Signal) (s) :
    (∃ a, f a = s) ↔ ∃ i, f (Sized.get i) = s := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨i,h⟩ := Sized.covers a
    exact ⟨i,congrArg f h⟩
  exact fun ⟨i,h⟩ => ⟨_,h⟩

def spread {α : Sort u} (f : α → Signal) := port fun x => ∃ a, f a = x

theorem inSpread {α : Sort u} [Sized α] (f : α → Signal) (x) :
    has (spread f) x ↔ ∃ a, f a = x :=
  portHas (f:=fun i => f (Sized.get i)) (showsRange f) x

class Code (α : Sort u) where
  send : α → Signal
  exact : ∀ {x y}, send x = send y → x = y
export Code (send)

def field (α : Sort u) [Code α] := spread (@send α _)

theorem sent {α : Sort u} [Sized α] [Code α] (x : α) : has (field α) (send x) :=
  (inSpread _ _).mpr ⟨x,rfl⟩

theorem getField {α : Sort u} [Sized α] [Code α] {s} (w : has (field α) s) :
    ∃ x : α, send x = s := (inSpread _ _).mp w

theorem inject {α : Sort u} [Code α] {x y : α} :
    send x = send y ↔ x = y := ⟨Code.exact,congrArg _⟩

instance : Code Nat := ⟨digit,fun h => digitEq.mp h⟩

instance : Code Prop := ⟨flag,fun h => flagEq.mp h⟩

instance : Code Type := ⟨tag,fun h => tagEq.mp h⟩

abbrev asToken (A : Type) : Code A := ⟨token A,fun p => tokenEq.mp p⟩

theorem nums : field Nat = numbers := by
  apply portOn
  exact showsRange (@send Nat _)

theorem tags : field Type = labels := by
  apply portOn
  exact fun _ => Iff.rfl

theorem labeled (A : Type) : @field A (asToken A) = tokens (tag A) := by
  unfold field spread tokens
  apply congrArg port
  funext s
  apply propext
  constructor
  · exact fun ⟨a,h⟩ => ⟨A,a,rfl,h⟩
  rintro ⟨B,b,e,q⟩
  cases tagEq.mp e
  exact ⟨b,q⟩

def graph {α : Sort u} [Code α] (f : α → Signal) :=
  spread fun a => pair (send a) (f a)

theorem readGraph {α : Sort u} [Code α] [Sized α] (f : α → Signal) (a : α) :
    look (graph f) (send a) = f a := by
  apply unique
  intro y
  rw [graph,inSpread]
  constructor
  · rintro ⟨x,h⟩
    rw [← inject.mp (pairEq.mp h).1]
    exact (pairEq.mp h).2
  exact fun h => ⟨a,pairEq.mpr ⟨rfl,h⟩⟩

instance (priority:=low) functionCode {α : Sort u} {β : α → Sort v} [Code α] [Sized α]
    [∀ a, Code (β a)] : Code ((a : α) → β a) where
  send f := graph fun a => send (f a)
  exact := by
    intro f g e
    funext a
    apply Code.exact
    have q := congrArg (fun s => look s (send a)) e
    rwa [readGraph,readGraph] at q

theorem readApp {α : Sort u} {β : α → Sort v} [Code α] [Sized α]
    [∀ a, Code (β a)] (f : ∀ a, β a) (x : α) :
    look (send f) (send x) = send (f x) :=
  readGraph _ x
end
end Kinetic

/- KineticLambda -/
namespace Kinetic
noncomputable section
universe u v w
variable {ι : Sort u} {e : ι → Signal} {A : ι → Sort v}
  [ca : ∀ i, Code (A i)] [sa : ∀ i, Sized (A i)] {n m : Nat}

abbrev line (e : ι → Signal) (A : ι → Sort v) [∀ i, Code (A i)] (t : PSigma A) :=
  pair (e t.1) (send t.2)

theorem Trace.call {B : (i : ι) → A i → Sort w} [∀ i a, Code (B i a)]
    {f : ∀ i a, B i a} {x : ∀ i, A i}
    (h : Trace e (fun i => send (f i)) n) (g : Trace e (fun i => send (x i)) m) :
    Trace e (fun i => send (f i (x i))) (n+m+1) :=
  (h.observe g).eq (fun _ => readApp _ _)

theorem Trace.tabulate {f : ∀ i, A i → Signal}
    (h : Trace e (fun i => field (A i)) n)
    (g : Trace (line e A) (fun z => f z.1 z.2) m) :
    Trace e (fun i => graph (f i)) (n+m+1) := by
  obtain ⟨r,a,b⟩ := h
  obtain ⟨s,c,d⟩ := g
  refine ⟨_,joinWire (H:=parallel) (by simp [binary]) a c,?_⟩
  intro i
  rw [parallel,b]
  unfold tensor graph spread
  apply congrArg port
  funext w
  apply propext
  constructor
  · rintro ⟨x,b,rfl⟩
    obtain ⟨j,rfl⟩ := getField b
    exact ⟨j,congrArg _ (d ⟨i,j⟩).symm⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,sent j,congrArg _ (d ⟨i,j⟩)⟩

theorem Trace.abs {B : (i : ι) → A i → Sort w} [∀ i a, Code (B i a)]
    {f : ∀ i a, B i a}
    (h : Trace e (fun i => field (A i)) n)
    (g : Trace (line e A) (fun z => send (f z.1 z.2)) m) :
    Trace e (fun i => send (f i)) (n+m+1) :=
  Trace.tabulate (f:=fun i a => send (f i a)) h g

theorem Trace.wk {x : ι → Signal}
    (g : Trace e x n) (A : ι → Sort v) [∀ i, Code (A i)] :
    Trace (line e A) (fun z => x z.1) (n+2) :=
  (g.pull fun z : PSigma A => z.1).prev

theorem Trace.var (e : ι → Signal) (A : ι → Sort v) [∀ i, Code (A i)] :
    Trace (line e A) (fun z => send z.2) 1 := Trace.top

theorem Tells.collapse {P : (i : ι) → A i → Prop}
    (h : Trace e (fun i => field (A i)) n)
    (g : Tells (line e A) (fun z => P z.1 z.2) m) :
    Tells e (fun i => ∀ x, P i x) ((n+m+1)+(n+1+1)+1) := by
  apply (Trace.tabulate (f:=fun i a => flag (P i a)) h g.lit |>.measure
    (Trace.tabulate (f:=fun _ _ => digit 1) h (Trace.one _))).iff
  intro i
  constructor
  · intro a x
    have q := congrArg (fun s => look s (send x)) a
    rw [readGraph,readGraph] at q
    exact (onFlag _).mp q
  intro a
  exact congrArg graph (funext (fun x => (onFlag _).mpr (a x)))

theorem Tells.witness {P : (i : ι) → A i → Prop}
    (h : Trace e (fun i => field (A i)) n)
    (g : Tells (line e A) (fun z => P z.1 z.2) m) :
    Tells e (fun i => ∃ x, P i x) ((n+(m+1)+1)+(n+1+1)+2) :=
  (Tells.collapse (P:=fun i a => ¬P i a) h g.neg).neg.iff (fun _ => by simp)
end
end Kinetic

/- KineticSwitch -/
namespace Kinetic
open Classical
noncomputable section
universe u v w
variable {ι : Sort u} {e x y : ι → Signal} {n m k : Nat}

theorem Trace.on (t : Trace e x n) :
    Tells e (fun i => Kinetic.on (x i)) (n+2) := t.measure (Trace.one e)

theorem Trace.relay (t : Trace e x n) :
    Trace (extend e) (fun z => x z.1) (n+2) :=
  (t.pull PSigma.fst).prev

theorem Trace.input (e : ι → Signal) : Trace (extend e) (fun z => z.2) 1 := Trace.top

theorem Tells.relay {p} (t : Tells e p n) :
    Tells (extend e) (fun z => p z.1) (n+2) := t.lit.relay

theorem Tells.pick {P : ι → Signal → Prop}
    (a : Tells (extend e) (fun z => P z.1 z.2) n)
    (h : ∀ i t, P i t ↔ x i = t) : Trace e x (n+2) := by
  apply (Tells.port a).only.eq
  intro i
  apply unique
  intro y
  have q : Kinetic.port (P i) = bank (fun _ : ULift.{1} Unit => x i) :=
    portOn (fun t => (h i t).trans ⟨fun b => ⟨⟨()⟩,b⟩,fun ⟨_,b⟩ => b⟩)
  rw [q,inBank]
  exact ⟨fun ⟨_,b⟩ => b,fun h => ⟨⟨()⟩,h⟩⟩

theorem Trace.switch {p : ι → Prop} [∀ i, Decidable (p i)] (a : Tells e p k)
    (b : Trace e x n) (c : Trace e y m) :
    Trace e (fun i => if p i then x i else y i) ((k+n)+(k+m)+33) := by
  let q := Trace.input e
  have d := (a.relay.both (b.relay.measure q)).any (a.neg.relay.both (c.relay.measure q))
  exact (Tells.pick (P:=fun i t => p i ∧ x i = t ∨ ¬p i ∧ y i = t) d
    (x:=fun i => if p i then x i else y i) (fun i t => by split <;> grind)).grow (by omega)

theorem Trace.nats (e : ι → Signal) : Trace e (fun _ => field Nat) 0 := by
  rw [nums]
  exact Trace.orig (f:=fun _ => numbers) (by simp [starts]) e

theorem Trace.allLabels (e : ι → Signal) : Trace e (fun _ => field Type) 0 := by
  rw [tags]
  exact Trace.orig (f:=fun _ => labels) (by simp [starts]) e

theorem Trace.cells {A : ι → Type} (a : Trace e (fun i => tag (A i)) n) :
    Trace e (fun i => @field (A i) (asToken (A i))) (n+1) :=
  ((a.after (Trace.orig (f:=tokens) (by simp [starts]) _)).eq
    (fun _ => (labeled _).symm)).grow (by omega)

theorem Trace.succ {x : ι → Nat} (a : Trace e (fun i => digit (x i)) n) :
    Trace e (fun i => digit (x i+1)) (n+1) :=
  ((a.after (Trace.orig (f:=step) (by simp [starts]) _)).eq
    (fun _ => by rw [step,valueDigit])).grow (by omega)

theorem Trace.digit (a : Nat) (e : ι → Signal) : Trace e (fun _ => Kinetic.digit a) a := by
  induction a with
  | zero => exact Trace.zero _
  | succ a ih => exact Trace.succ ih

theorem Trace.booleans (e : ι → Signal) : Trace e (fun _ => field Prop) 16 := by
  have a := ((Trace.zero _).measure (Trace.input e)).any ((Trace.one _).measure (Trace.input e))
  apply ((Tells.port (P:=fun _ x => Kinetic.digit 0 = x ∨ Kinetic.digit 1 = x) a).eq ?_).grow (by omega)
  intro i
  unfold field spread
  apply congrArg port
  funext t
  apply propext
  constructor
  · rintro (rfl|rfl)
    · exact ⟨False,show flag False = _ by simp [flag]⟩
    · exact ⟨True,show flag True = _ by simp [flag]⟩
  rintro ⟨p,rfl⟩
  change _ = flag p ∨ _ = flag p
  unfold flag
  split <;> simp
end
end Kinetic

/- KineticGraphs -/
namespace Kinetic
open Classical
noncomputable section
universe u v w
variable {ι : Sort u} {e : ι → Signal} {A : ι → Sort v}
  [ca : ∀ i, Code (A i)] [sa : ∀ i, Sized (A i)] {n m k : Nat}

def assembled (α : Sort v) [Code α] (b : α → Signal) (s : Signal) : Prop :=
  s = graph (fun x : α => look s (send x)) ∧ ∀ x, has (b x) (look s (send x))

theorem fullGraph {α : Sort v} {β : α → Sort w} [Code α] [Sized α] [∀ a, Code (β a)]
    [∀ a, Sized (β a)] :
    port (assembled α (fun x => field (β x))) = field (∀ x, β x) := by
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨e,h⟩
    let f (x) := choose (getField (h x))
    refine ⟨f,?_⟩
    exact (congrArg graph (funext (fun x => choose_spec (getField (h x))))).trans e.symm
  rintro ⟨f,rfl⟩
  refine ⟨congrArg graph (funext fun a => (readApp f a).symm),?_⟩
  intro x
  rw [readApp]
  exact sent _

theorem Trace.fiber {B : (i : ι) → A i → Sort w} [∀ i a, Code (B i a)]
    [∀ i a, Sized (B i a)]
    (h : Trace e (fun i => field (A i)) n)
    (b : Trace (line e A) (fun z => field (B z.1 z.2)) m) :
    Trace e (fun i => field (∀ x, B i x)) (3*n+m+35) := by
  let D := fun z : PSigma (fun _ : ι => Signal) => A z.1
  let l := Trace.input e
  have x := (l.wk D).observe (Trace.var (extend e) D)
  have a := l.measure (Trace.tabulate (f:=fun z j => look z.2 (send j)) h.relay x)
  have s := (Trace.source (line (extend e) D)).l.l.pair (Trace.var (extend e) D)
  have t := s.eq (y:=fun z => line e A ⟨z.1.1,z.2⟩)
    (fun _ => by unfold line extend; rw [leftPair,leftPair])
  have u := t.after (b.pull (fun z : PSigma D => ⟨z.1.1,z.2⟩))
  have v := Tells.collapse (P:=fun z j => has (field (B z.1 j)) (look z.2 (send j)))
    h.relay (u.inside x)
  have w := Tells.port (P:=fun i => assembled (A i) (fun j => field (B i j))) (a.both v)
  exact (w.eq fun _ => fullGraph).grow (by omega)
end
end Kinetic

/- KineticRoute -/
namespace Kinetic
noncomputable section
universe u v w

def Routed {ι : Sort u} (e : ι → Signal) {α : Sort v} [Code α]
    (f : ι → α) (n : Nat) := Trace e (fun i => send (f i)) n

def Area (α : Sort v) [Code α] (n : Nat) :=
  Trace (fun _ : Unit => digit 0) (fun _ => field α) n

def Built {α : Sort v} [Code α] (x : α) (n : Nat) :=
  Routed (fun _ : Unit => digit 0) (fun _ => x) n
variable {ι : Sort u} {e : ι → Signal} {α : Sort v} {β : Sort w}
    [Code α] [Code β] {x y : ι → α} {t : α} {n m : Nat}

theorem constWire {s : Signal} (h : Trace (fun _ : Unit => digit 0) (fun _ => s) n)
    (e : ι → Signal) : Trace e (fun _ => s) (n+1) :=
  (Trace.zero _).after (h.pull (fun _ => ()))

theorem Area.trace (h : Area α n) (e : ι → Signal) :
    Trace e (fun _ => field α) (n+1) := constWire h e

theorem Built.here (h : Built t n) (e : ι → Signal) :
    Routed e (fun _ => t) (n+1) := constWire h e

theorem Routed.trace (h : Routed e x n) : Trace e (fun i => send (x i)) n := h

theorem Routed.grow (h : Routed e x n) (a : n ≤ m) : Routed e x m := h.trace.grow a

theorem Built.grow (h : Built t n) (a : n ≤ m) : Built t m := Routed.grow h a

theorem Area.nat : Area Nat 0 := Trace.nats _

theorem Area.prop : Area Prop 16 := Trace.booleans _

theorem Area.type : Area Type 0 := Trace.allLabels _

abbrev consE (e : ι → Signal) (α : Sort v) [Code α] :=
  line e (fun _ => α)

theorem Routed.var (e : ι → Signal) (α : Sort v) [Code α] :
    Routed (consE e α) (fun i => i.2) 1 := Trace.var _ _

theorem Routed.wk (h : Routed e x n) (β : Sort w) [Code β] :
    Routed (consE e β) (fun i => x i.1) (n+2) := h.trace.wk _

theorem Routed.nat (k : Nat) (e : ι → Signal) : Routed e (fun _ => k) k :=
  Trace.digit _ _

theorem Routed.is (h : Routed e x n) (g : Routed e y m) :
    Routed e (fun i => x i = y i) (n+m+1) :=
  (h.trace.measure g.trace).iff fun _ => inject

theorem Routed.tells {p : ι → Prop} (h : Routed e p n) : Tells e p n := h
variable [Sized α]

theorem Area.arr (h : Area α n) (g : Area β m) [Sized β] : Area (α → β) (3*n+(m+1)+35) :=
  Trace.fiber (A:=fun _ => α) (B:=fun _ _ => β) h (g.trace _)

theorem Routed.ap {f : ι → α → β} (h : Routed e f n) (g : Routed e x m) :
    Routed e (fun i => f i (x i)) (n+m+1) :=
  Trace.call (A:=fun _ => α) (B:=fun _ _ => β) (f:=f) (x:=x) h g

theorem Routed.abs {f : ι → α → β} (a : Area α n)
    (g : Routed (consE e α) (fun z => f z.1 z.2) m) :
    Routed e f (n+1+m+1) :=
  Trace.abs (A:=fun _ => α) (B:=fun _ _ => β) (f:=f) (a.trace _) g

theorem Routed.all {p : ι → α → Prop} (a : Area α n)
    (g : Routed (consE e α) (fun z => p z.1 z.2) m) :
    Routed e (fun i => ∀ x, p i x) ((n+1+m+1)+(n+1+1+1)+1) :=
  Tells.collapse (P:=p) (a.trace _) g

theorem Routed.some {p : ι → α → Prop} (a : Area α n)
    (g : Routed (consE e α) (fun z => p z.1 z.2) m) :
    Routed e (fun i => ∃ x, p i x) ((n+1+(m+1)+1)+(n+1+1+1)+2) :=
  Tells.witness (P:=p) (a.trace _) g

theorem Routed.lam {g : PSigma (fun _ : ι => α) → β} (a : Area α n)
    (h : Routed (consE e α) g m) :
    Routed e (fun i x => g ⟨i,x⟩) (n+1+m+1) :=
  Routed.abs (f:=fun i x => g ⟨i,x⟩) a h

theorem Routed.every {g : PSigma (fun _ : ι => α) → Prop} (a : Area α n)
    (h : Routed (consE e α) g m) :
    Routed e (fun i => ∀ x, g ⟨i,x⟩) ((n+1+m+1)+(n+1+1+1)+1) :=
  Routed.all (p:=fun i x => g ⟨i,x⟩) a h

theorem Routed.any {g : PSigma (fun _ : ι => α) → Prop} (a : Area α n)
    (h : Routed (consE e α) g m) :
    Routed e (fun i => ∃ x, g ⟨i,x⟩) ((n+1+(m+1)+1)+(n+1+1+1)+2) :=
  Routed.some (p:=fun i x => g ⟨i,x⟩) a h
end
end Kinetic

/- KineticSolve -/
namespace Kinetic
open Classical
noncomputable section
universe u v w

theorem lookTrue {α : Sort u} [Sized α] [Code α] (P : α → Prop) (s : Signal) :
    on (look (send P) s) ↔ ∃ a, send a = s ∧ P a := by
  constructor
  · intro h
    unfold on look takeOne at h
    split at h
    · rename_i g
      have z := (choose_spec g).1
      rw [h] at z
      change has (spread (fun a => pair (send a) (flag (P a)))) (pair s (digit 1)) at z
      obtain ⟨a,e⟩ := (inSpread _ _).mp z
      exact ⟨a,(pairEq.mp e).1,(onFlag _).mp (pairEq.mp e).2⟩
    exact False.elim ((by decide : (0:Nat) ≠ 1) (digitEq.mp h))
  rintro ⟨a,rfl,w⟩
  rw [readApp]
  exact (onFlag _).mpr w
variable {ι : Sort u} {e : ι → Signal} {α : Sort v} [Code α]
    {x y : ι → α} {p q : ι → Prop} {n m k : Nat}

theorem Routed.and (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i ∧ q i) (n+m+5) := a.tells.both b.tells

theorem Routed.or (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i ∨ q i) (n+m+8) := a.tells.any b.tells

theorem Routed.imp (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i → q i) (n+m+9) := a.tells.ifThen b.tells

theorem Routed.iff (a : Routed e p n) (b : Routed e q m) :
    Routed e (fun i => p i ↔ q i) (n+m+1) := a.tells.equiv b.tells

theorem Routed.neg (a : Routed e p n) :
    Routed e (fun i => ¬ p i) (n+1) := a.tells.neg

theorem Routed.ite [∀ i, Decidable (p i)] (a : Routed e p n)
    (b : Routed e x m) (c : Routed e y k) :
    Routed e (fun i => if p i then x i else y i) ((m+k)+2*n+33) :=
  ((Trace.switch a.tells b.trace c.trace).eq
    (y:=fun i => send (if p i then x i else y i)) (fun _ => by split <;> rfl)).grow (by omega)

theorem Routed.succ {x : ι → Nat} (a : Routed e x n) :
    Routed e (fun i => Nat.succ (x i)) (n+1) := Trace.succ a

theorem Routed.no (e : ι → Signal) : Routed e (fun _ => False) 2 := Tells.no _

theorem Routed.solve [Sized α] {P : ι → α → Prop} {x : ι → α}
    (h : Routed e P n) (a : ∀ i v, P i v ↔ x i = v) :
    Routed e x (n+8) := by
  have z := (h.trace.relay.observe (Trace.input e)).on
  apply Tells.pick (x:=fun i => send (x i)) (P:=fun i s => on (look (send (P i)) s)) z
  intro i w
  rw [lookTrue]
  constructor
  · rintro ⟨b,rfl,u⟩
    exact congrArg send ((a i b).mp u)
  intro u
  exact ⟨x i,u,(a i _).mpr rfl⟩

theorem Built.solve [Sized α] {P : α → Prop} {x : α} (h : Built P n)
    (a : ∀ v, P v ↔ x = v) : Built x (n+8) :=
  Routed.solve (P:=fun _ => P) h (fun _ => a)

theorem Built.ap {β : Sort w} [Code β] [Sized α] {f : α → β} {x : α}
    (h : Built f n) (g : Built x m) : Built (f x) (n+m+1) :=
  Routed.ap (f:=fun _ => f) (x:=fun _ => x) h g

theorem Built.transfer {a b : α} (u : Built a n) (h : a = b) : Built b n := by
  rw [← h]
  exact u
end
end Kinetic

/- KineticNat -/
namespace Kinetic
noncomputable section
universe u

def count {α : Sort u} (a : α) (b : Nat → α → α) : Nat → α
  | 0 => a
  | k+1 => b k (count a b k)

theorem countSpec {α : Sort u} (a : α) (b : Nat → α → α) (g : Nat → α) :
    (g 0 = a ∧ ∀ k, g (k+1) = b k (g k)) ↔ count a b = g := by
  constructor
  · intro d
    funext k
    induction k with
    | zero => exact d.1.symm
    | succ k ih => rw [count,ih,d.2]
  rintro rfl
  exact ⟨rfl,fun _ => rfl⟩

theorem Built.count {α : Sort u} [Code α] [Sized α] [Sized (Nat → α)] [Sized (α → α)] [Sized (Nat → α → α)] {n} (a : Area α n) :
    Built (@Kinetic.count α) (100*n+1000) := by
  apply Built.grow
  · apply Routed.abs a
    apply Routed.abs (Area.nat.arr (a.arr a))
    apply Routed.solve (α:=Nat→α) (ι:=PSigma (fun _ : PSigma (fun _ : Unit => α) => Nat → α → α))
      (P:=fun i g => g 0 = i.1.2 ∧ ∀ k, g (k+1) = i.2 k (g k))
    · apply Routed.abs (Area.nat.arr a)
      apply Routed.and
      · exact ((Routed.var _ (Nat → α)).ap (Routed.nat 0 _)).is
          (((Routed.var _ α).wk (Nat → α → α)).wk (Nat → α))
      apply Routed.all Area.nat
      exact (((Routed.var _ (Nat → α)).wk Nat).ap (Routed.var _ Nat).succ).is
        (((((Routed.var _ (Nat → α → α)).wk (Nat → α)).wk Nat).ap (Routed.var _ Nat)).ap
          (((Routed.var _ (Nat → α)).wk Nat).ap (Routed.var _ Nat)))
    · exact fun _ => countSpec _ _
  omega
end
end Kinetic

/- KineticArithmetic -/
namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field

theorem Built.add : Built (Nat.add) (2000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count x (fun _ t => Nat.succ t))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.var _
          Nat)).ap (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat
          ((Routed.var _ Nat).succ)))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih => rw [Kinetic.count,ih];rfl
  decide

theorem Built.mul : Built (Nat.mul) (4000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count 0 (fun _ t => Nat.add t x))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.nat 0 _)).ap
          (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat (((Built.add.here
          _).ap (Routed.var _ Nat)).ap (((Routed.var _ Nat).wk Nat).wk Nat))))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih => rw [Kinetic.count,ih];rfl
  decide

theorem Built.power : Built (fun x y : Nat => x^y) (6000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count 1 (fun _ t => Nat.mul t x))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.nat 1 _)).ap
          (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat (((Built.mul.here
          _).ap (Routed.var _ Nat)).ap (((Routed.var _ Nat).wk Nat).wk Nat))))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih => rw [Kinetic.count,Nat.pow_succ,ih];rfl
  decide

theorem Built.le : Built (Nat.le) (3000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x y : Nat => ∃ i, Nat.add x i = y)
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (Routed.any
          (α:=Nat) Area.nat ((((Built.add.here _).ap (((Routed.var _ Nat).wk Nat).wk Nat)).ap (Routed.var _
          Nat)).is ((Routed.var _ Nat).wk Nat)))))
    · funext x y
      apply propext
      constructor
      · rintro ⟨i,rfl⟩;exact Nat.le_add_right ..
      intro h
      exact ⟨y-x,Nat.add_sub_of_le h⟩
  decide

theorem Built.lt : Built (Nat.lt) (4000) := by
  apply Built.grow
  · exact (Routed.lam (α:=Nat) (β:=(Nat → Prop)) Area.nat (Routed.lam (α:=Nat) (β:=Prop) Area.nat (((Built.le.here
        _).ap (((Routed.var _ Nat).wk Nat).succ)).ap (Routed.var _ Nat))))
  decide

theorem Built.sub : Built (Nat.sub) (4000) := by
  apply Built.grow
  · apply Built.transfer (a:=fun x : Nat => Kinetic.count x (fun _ t => Kinetic.count 0 (fun i _ => i) t))
    · exact (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat ((((Built.count Area.nat).here _).ap (Routed.var _
          Nat)).ap (Routed.lam (α:=Nat) (β:=(Nat → Nat)) Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat
          (((((Built.count Area.nat).here _).ap (Routed.nat 0 _)).ap (Routed.lam (α:=Nat) (β:=(Nat → Nat))
          Area.nat (Routed.lam (α:=Nat) (β:=Nat) Area.nat ((Routed.var _ Nat).wk Nat)))).ap (Routed.var _ Nat))))))
    · funext x y
      induction y with
      | zero => rfl
      | succ y ih =>
        rw [Kinetic.count,ih]
        change Kinetic.count 0 (fun i _ => i) (x-y) = x-Nat.succ y
        rw [Nat.sub_succ]
        cases x-y <;> rfl
  decide
end
end Kinetic

/- KineticClosed -/
namespace Kinetic
open Classical
noncomputable section
universe u
variable {ι : Sort u} {e x : ι → Signal} {p : PSigma (fun _ : ι => Signal) → Prop} {n m : Nat}

theorem Tells.forallWire (h : Tells (extend e) p n) :
    Tells e (fun i => ∀ s, p ⟨i,s⟩) (n+8) :=
  Tells.throughout (P:=fun i s => p ⟨i,s⟩) h

theorem Tells.existsWire (h : Tells (extend e) p n) :
    Tells e (fun i => ∃ s, p ⟨i,s⟩) (n+6) :=
  Tells.somewhere (P:=fun i s => p ⟨i,s⟩) h

theorem Tells.toPort (h : Tells (extend e) p n) :
    Trace e (fun i => Kinetic.port (fun s => p ⟨i,s⟩)) (n+1) :=
  Tells.port (P:=fun i s => p ⟨i,s⟩) h
end
end Kinetic

/- KineticZones -/
namespace Kinetic
open Classical
noncomputable section
universe u

def Zone {ι : Sort u} (e : ι → Signal) (A : ι → Type) [∀ i, Code (A i)] (n : Nat) :=
  Trace e (fun i => field (A i)) n

def Live {ι : Sort u} (e : ι → Signal) {A : ι → Type} [∀ i, Code (A i)]
    (a : (i : ι) → A i) (n : Nat) := Trace e (fun i => send (a i)) n
variable {ι : Sort u} {e : ι → Signal} {A B : ι → Type}
  [ca : ∀ i, Code (A i)] [cb : ∀ i, Code (B i)] {k n m : Nat}
  {a b : ∀ i, A i} {f : ∀ i, A i → B i}

theorem Zone.wire (h : Zone e A n) : Trace e (fun i => field (A i)) n := h

theorem Live.wire (h : Live e a n) : Trace e (fun i => send (a i)) n := h

theorem Live.bump (h : Live e a n) (q : n ≤ m) : Live e a m := h.wire.grow q

theorem Live.congr (h : Live e a n) (q : ∀ i, a i = b i) : Live e b n := by
  rw [← funext q]; exact h

theorem Live.routed {α : Type} [Code α] {x : ι → α} (h : Live e x n) : Routed e x n := h

theorem Routed.live {α : Type} [Code α] {x : ι → α} (h : Routed e x n) : Live e x n := h

theorem Area.localize {α : Type} [Code α] (h : Area α n) (e : ι → Signal) :
    Zone e (fun _ => α) (n+1) := h.trace e

theorem Built.localize {α : Type} [Code α] {x : α} (h : Built x n) (e : ι → Signal) :
    Live e (fun _ => x) (n+1) := h.here e

theorem Zone.down (h : Zone e A n) (_b : Zone e B m) :
    Zone (line e B) (fun i => A i.1) (n+2) := h.wire.wk B

theorem Live.down (h : Live e a n) (_b : Zone e B m) :
    Live (line e B) (fun i => a i.1) (n+2) := h.wire.wk B

theorem Zone.here (_h : Zone e A n) :
    Live (line e A) (fun i => i.2) 1 := Trace.var _ _

theorem Zone.arr (h : Zone e A n) (g : Zone e B m) :
    Zone e (fun i => A i → B i) (3*n+(m+2)+35) :=
  Trace.fiber (A:=A) (B:=fun i _ => B i) h (g.wire.wk _)

theorem Live.call {D : (i : ι) → A i → Type} [∀ i x, Code (D i x)]
    {f : (i : ι) → (x : A i) → D i x} (h : Live e f n) (g : Live e a m) :
    Live e (fun i => f i (a i)) (n+m+1) :=
  Trace.call (A:=A) (B:=D) (f:=f) (x:=a) h g

theorem Zone.lam {D : PSigma A → Type} [∀ t, Code (D t)] {g : ∀ t, D t}
    (h : Zone e A n) (b : Live (line e A) g m) :
    Live e (fun i x => g ⟨i,x⟩) (n+m+1) :=
  Trace.abs (A:=A) (B:=fun i x => D ⟨i,x⟩) (f:=fun i x => g ⟨i,x⟩) h b

theorem Zone.every {g : PSigma A → Prop} (h : Zone e A n) (b : Live (line e A) g m) :
    Live e (fun i => ∀ x, g ⟨i,x⟩) ((n+m+1)+(n+1+1)+1) :=
  Tells.collapse (A:=A) (P:=fun i x => g ⟨i,x⟩) h b

theorem Zone.any {g : PSigma A → Prop} (h : Zone e A n) (b : Live (line e A) g m) :
    Live e (fun i => ∃ x, g ⟨i,x⟩) ((n+(m+1)+1)+(n+1+1)+2) :=
  Tells.witness (A:=A) (P:=fun i x => g ⟨i,x⟩) h b
variable {p q : ι → Prop}

theorem Live.is (h : Live e a n) (g : Live e b m) :
    Live e (fun i => a i = b i) (n+m+1) :=
  (h.wire.measure g.wire).iff fun _ => inject

theorem Live.succ {a : ι → Nat} (h : Live e a n) :
    Live e (fun i => Nat.succ (a i)) (n+1) := h.routed.succ

theorem Live.nat (k : Nat) (e : ι → Signal) :
    Live e (fun _ => k) k := Routed.nat k e

theorem Live.no (e : ι → Signal) : Live e (fun _ => False) 2 := Routed.no e

theorem Live.and (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i ∧ q i) (n+m+5) := x.routed.and y.routed

theorem Live.or (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i ∨ q i) (n+m+8) := x.routed.or y.routed

theorem Live.imp (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i → q i) (n+m+9) := x.routed.imp y.routed

theorem Live.iff (x : Live e p n) (y : Live e q m) :
    Live e (fun i => p i ↔ q i) (n+m+1) := x.routed.iff y.routed

theorem Live.neg (x : Live e p n) :
    Live e (fun i => ¬p i) (n+1) := x.routed.neg

theorem Live.ite [∀ i, Decidable (p i)] (x : Live e p k) (h : Live e a n) (g : Live e b m) :
    Live e (fun i => if p i then a i else b i) ((n+m)+2*k+33) :=
  ((Trace.switch x.routed.tells h.wire g.wire).eq
    (y:=fun i => send (if p i then a i else b i)) (fun _ => by split <;> rfl)).grow (by omega)

theorem Live.solve {r : ∀ i, A i → Prop} (h : Live e r n)
    (q : ∀ i x, r i x ↔ a i = x) : Live e a (n+8) := by
  let z := (h.wire.relay.observe (Trace.input e)).on
  apply Tells.pick (x:=fun i => send (a i)) (P:=fun i s => on (look (send (r i)) s)) z
  intro i w
  rw [lookTrue (r i)]
  constructor
  · rintro ⟨b,rfl,u⟩
    exact congrArg send ((q i b).mp u)
  intro u
  exact ⟨a i,u,(q i _).mpr rfl⟩
end
end Kinetic

/- KineticBounds -/
namespace Kinetic
open Classical
noncomputable section
universe u
variable {ι : Sort u} {e : ι → Signal} {A : ι → Type}
  [ca : ∀ i, Code (A i)] {n m : Nat}

abbrev Zone.plus (_h : Zone e A n) := line e A

theorem Live.close {α : Type} [Code α] {x : α}
    (h : Live (fun _ : Unit => digit 0) (fun _ => x) n) :
    Built x n := h
end
end Kinetic

/- KineticExtrema -/
namespace Kinetic
open Classical
noncomputable section
attribute [local irreducible] Routed Trace send graph pair digit port rep make field

def minP (p : Nat → Prop) (n : Nat) := p n ∧ ∀ k, p k → n ≤ k

def ansP (p : Nat → Prop) (n : Nat) :=
  TreeColors.Peak p n ∨ (¬ ∃ i, TreeColors.Peak p i) ∧ n = 0

def ansM (p : Nat → Prop) (n : Nat) :=
  minP p n ∨ (¬ ∃ i, p i) ∧ n = 0

theorem ansPExact (p n) : ansP p n ↔ TreeColors.peak p = n := by
  unfold ansP TreeColors.peak
  split
  · rename_i h
    have k := choose_spec h
    exact ⟨fun a => let b := a.resolve_right (fun u => u.1 h)
                    Nat.le_antisymm (b.2 _ k.1) (k.2 _ b.1),fun e => Or.inl (e ▸ k)⟩
  rename_i h
  exact ⟨fun a => (a.resolve_left (fun b => h ⟨_,b⟩)).2.symm,fun e => Or.inr ⟨h,e.symm⟩⟩

theorem ansMExact (p n) : ansM p n ↔ TreeColors.minimum p = n := by
  unfold ansM
  by_cases h : ∃ i, p i
  · have k := TreeColors.minimumSpec h
    exact ⟨fun a => let b := a.resolve_right (fun u => u.1 h)
                    Nat.le_antisymm (k.2 _ b.1) (b.2 _ k.1),fun e => Or.inl (e ▸ k)⟩
  rw [TreeColors.minimum,dite_eq_right h]
  exact ⟨fun a => (a.resolve_left (fun b => h ⟨_,b.1⟩)).2.symm,fun e => Or.inr ⟨h,e.symm⟩⟩

theorem Built.peakP : Built (TreeColors.Peak) (4000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Routed.var _ (Nat → Prop)).wk Nat).ap (Routed.var _ Nat)).and (Routed.every (α:=Nat) Area.nat
        (((((Routed.var _ (Nat → Prop)).wk Nat).wk Nat).ap (Routed.var _ Nat)).imp (((Built.le.here _).ap (Routed.var
        _ Nat)).ap ((Routed.var _ Nat).wk Nat)))))))
  decide

theorem Built.minP : Built (minP) (4000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Routed.var _ (Nat → Prop)).wk Nat).ap (Routed.var _ Nat)).and (Routed.every (α:=Nat) Area.nat
        (((((Routed.var _ (Nat → Prop)).wk Nat).wk Nat).ap (Routed.var _ Nat)).imp (((Built.le.here _).ap
        ((Routed.var _ Nat).wk Nat)).ap (Routed.var _ Nat)))))))
  decide

theorem Built.peakAns : Built (ansP) (9000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Built.peakP.here _).ap ((Routed.var _ (Nat → Prop)).wk Nat)).ap (Routed.var _ Nat)).or
        (((Routed.any (α:=Nat) Area.nat (((Built.peakP.here _).ap (((Routed.var _ (Nat → Prop)).wk Nat).wk Nat)).ap
        (Routed.var _ Nat))).neg).and ((Routed.var _ Nat).is (Routed.nat 0 _))))))
  decide

theorem Built.minAns : Built (ansM) (5000) := by
  apply Built.grow
  · exact (Routed.lam (α:=(Nat → Prop)) (β:=(Nat → Prop)) (Area.nat.arr Area.prop) (Routed.lam (α:=Nat) (β:=Prop)
        Area.nat ((((Built.minP.here _).ap ((Routed.var _ (Nat → Prop)).wk Nat)).ap (Routed.var _ Nat)).or
        (((Routed.any (α:=Nat) Area.nat ((((Routed.var _ (Nat → Prop)).wk Nat).wk Nat).ap (Routed.var _
        Nat))).neg).and ((Routed.var _ Nat).is (Routed.nat 0 _))))))
  decide

theorem Built.peak : Built TreeColors.peak 10000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.prop)
    apply Routed.solve (P:=fun i => ansP i.2)
    · exact (Built.peakAns.here _).ap (Routed.var _ _)
    exact fun _ => ansPExact _
  decide

theorem Built.mini : Built TreeColors.minimum 6000 := by
  apply Built.grow
  · apply Routed.abs (Area.nat.arr Area.prop)
    apply Routed.solve (P:=fun i => ansM i.2)
    · exact (Built.minAns.here _).ap (Routed.var _ _)
    exact fun _ => ansMExact _
  decide
end
end Kinetic

/- KineticLists -/
namespace Kinetic
open Classical
noncomputable section
universe u

theorem apart {s t n} : pair s t ≠ digit n := fun h => same.mp h

theorem apart' {s t n} : digit n ≠ pair s t := fun h => apart h.symm

def chainCode {α : Type} (f : α → Signal) : List α → Signal
  | [] => digit 0
  | a :: b => pair (f a) (chainCode f b)

theorem chainInj {α : Type} {f : α → Signal} {l r : List α}
    (h : ∀ a ∈ l, ∀ b, f a = f b → a = b) (q : chainCode f l = chainCode f r) : l = r := by
  induction l generalizing r with
  | nil => cases r with
    | nil => rfl
    | cons => exact False.elim (apart' q)
  | cons a l ih => cases r with
    | nil => exact False.elim (apart q)
    | cons b r =>
      have p := pairEq.mp q
      rw [h a List.mem_cons_self b p.1,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) p.2]

instance {α : Type} [Code α] : Code (List α) :=
  ⟨chainCode send,fun q => chainInj (fun _ _ _ r => Code.exact r) q⟩

def chains (a : Signal) (s : Signal) : Prop :=
  ∀ w, has w (digit 0) → (∀ x y, has a x → has w y → has w (pair x y)) → has w s

def listSet (a : Signal) := port (chains a)

theorem listsAre {α : Type} [Code α] (x : Signal) :
    chains (field α) x ↔ ∃ l : List α, send l = x := by
  constructor
  · intro h
    apply getField (α:=List α)
    apply h
    · exact sent ([] : List α)
    intro a b u v
    obtain ⟨y,rfl⟩ := getField u
    obtain ⟨ys,rfl⟩ := getField v
    exact sent (y::ys)
  rintro ⟨l,rfl⟩ w b q
  induction l with
  | nil => exact b
  | cons a l ih => exact q _ _ (sent a) ih

theorem lists (α : Type) [Code α] : listSet (field α) = field (List α) :=
  congrArg port (funext fun s => propext (listsAre s))
variable {ι : Sort u} {e x : ι → Signal} {A : ι → Type}
  [ca : ∀ i, Code (A i)] {n m : Nat}

theorem Trace.chains (h : Trace e x n) :
    Trace e (fun i => listSet (x i)) (n+128) := by
  let s := Trace.input e
  let w := Trace.input (extend e)
  let a := Trace.input (extend (extend e))
  let b := Trace.input (extend (extend (extend e)))
  have v := (h.relay.relay.relay.relay.inside a.relay).ifThen
    ((w.relay.relay.inside b).ifThen (w.relay.relay.inside (a.relay.pair b)))
  have q := (w.inside (Trace.zero _)).ifThen
    (v.forallWire.forallWire.ifThen (w.inside s.relay))
  exact q.forallWire.toPort.grow (by omega)

theorem Zone.list (h : Zone e A n) : Zone e (fun i => List (A i)) (n+128) :=
  h.wire.chains.eq (fun _ => lists _)

theorem Live.nil (_h : Zone e A n) :
    Live e (fun i => ([] : List (A i))) 0 := Trace.zero e

theorem Live.cons (h : Zone e A n) : Live e (fun i => @List.cons (A i)) (2*n+160) := by
  have z := h.list.down h
  have q : Live (line (line e A) (fun i => List (A i.1)))
      (fun j => j.1.2 :: j.2) 5 := (h.here.down z).wire.pair z.here.wire
  have t := h.lam (z.lam q)
  exact t.bump (by omega)
end
end Kinetic

/- KineticMember -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

def containsItem (A : Type) (l : List A) (x : A) := x ∈ l

theorem Live.length {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.length (A i)) (16*u0+2000) := by
  apply Live.bump
  · let h3 := (zA.list).arr (Area.nat.localize e)
    let h4 := h3.here
    let h5 := zA.down h3
    let h11 := h5.down h5
    let h12 := h11.list
    let h13 := h12.here
    let h15 := (h4.down h5).down h12
    let h24 := (h15.call (((Live.cons (h11.down h12)).call ((h5.here).down h12)).call h13)).is ((h15.call h13).succ)
    refine Live.solve (h3.lam (((h4.call (Live.nil h5)).is (Live.nat 0 h3.plus)).and (h5.every (h12.every h24)))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l
      induction l with
      | nil => exact b.symm
      | cons y l ih => rw [t,List.length_cons,ih]
    rintro rfl
    exact ⟨rfl,fun _ _ => rfl⟩
  omega

theorem Live.mem {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => containsItem (A i)) (35*u0+5000) := by
  apply Live.bump
  · let h4 := (zA.list).arr (zA.arr (Area.prop.localize e))
    let h6 := zA.down h4
    let h7 := h6.here
    let h8 := (h4.here).down h6
    let h9 := h6.down h6
    let h16 := h9.list
    let h18 := h9.down h16
    let h19 := h18.here
    let h21 := (h8.down h16).down h18
    let h25 := (h7.down h16).down h18
    let h27 := (h16.here).down h18
    let h34 := (h19.is h25).or ((h21.call h27).call h19)
    let h37 := h16.every (h18.every (((h21.call (((Live.cons (h18.down h18)).call h25).call h27)).call h19).is h34))
    refine Live.solve (h4.lam ((h6.every (((h8.call (Live.nil h9)).call h7).is (Live.no h6.plus))).and (h6.every h37))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l x
      induction l with
      | nil => exact (propext (List.mem_nil_iff _)).trans (b x).symm
      | cons y l ih => rw [t,← ih];exact propext List.mem_cons
    rintro rfl
    exact ⟨fun _ => propext (List.mem_nil_iff _),fun _ _ _ => propext List.mem_cons⟩
  omega
end
end Kinetic

/- KineticListOps -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

def appendList (A : Type) (l r : List A) := l ++ r

theorem Live.append {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => appendList (A i)) (300000*(u0+1)) := by
  apply Live.bump
  · let h1 := zA.list
    let h3 := h1.arr (h1.arr h1)
    let h4 := h3.here
    let h5 := zA.down h3
    let h6 := h5.list
    let h7 := h6.here
    let h16 := h5.down h5
    let h17 := h16.list
    let h19 := h16.down h17
    let h20 := h19.list
    let h21 := h20.here
    let h24 := ((h4.down h5).down h17).down h20
    let h29 := (Live.cons (h19.down h20)).call (((h5.here).down h17).down h20)
    let h30 := (h17.here).down h20
    let h39 := h17.every (h20.every (((h24.call (h29.call h30)).call h21).is (h29.call ((h24.call h30).call h21))))
    refine Live.solve (h3.lam ((h6.every ((((h4.down h6).call (Live.nil (h5.down h6))).call h7).is h7)).and (h5.every h39))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext l r
      induction l with
      | nil => exact (b r).symm
      | cons x l ih => rw [t,← ih];rfl
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  omega

theorem Live.map {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) {B : ι → Type} [∀ i, Code (B i)] {u1 : Nat} (zB : Zone e B u1) :
    Live e (fun i => @List.map (A i) (B i)) (300000*(u0+u1+1)) := by
  apply Live.bump
  · let h5 := (zA.arr zB).arr ((zA.list).arr (zB.list))
    let h7 := zA.down h5
    let h8 := zB.down h5
    let h9 := h7.arr h8
    let h10 := h9.here
    let h11 := (h5.here).down h9
    let h13 := h7.down h9
    let h16 := h8.down h9
    let h21 := h13.down h13
    let h22 := h21.list
    let h23 := h22.here
    let h27 := (h10.down h13).down h22
    let h28 := ((h11.down h13).down h22).call h27
    let h31 := (h13.here).down h22
    let h41 := ((Live.cons ((h16.down h13).down h22)).call (h27.call h31)).call (h28.call h23)
    let h45 := h9.every (h13.every (h22.every ((h28.call (((Live.cons (h21.down h22)).call h31).call h23)).is h41)))
    refine Live.solve (h5.lam ((h9.every (((h11.call h10).call (Live.nil h13)).is (Live.nil h16))).and h45)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext m l
      induction l with
      | nil => exact (b m).symm
      | cons x l ih => rw [t,← ih];exact List.map_cons
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => List.map_cons⟩
  omega

theorem Live.flatMap {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) {B : ι → Type} [∀ i, Code (B i)] {u1 : Nat} (zB : Zone e B u1) :
    Live e (fun i => @List.flatMap (A i) (B i)) (5000000*(u0+u1+1)) := by
  apply Live.bump
  · let h1 := zB.list
    let h5 := (zA.arr h1).arr ((zA.list).arr h1)
    let h7 := zA.down h5
    let h8 := zB.down h5
    let h10 := h7.arr (h8.list)
    let h11 := h10.here
    let h12 := (h5.here).down h10
    let h14 := h7.down h10
    let h17 := h8.down h10
    let h22 := h14.down h14
    let h23 := h22.list
    let h24 := h23.here
    let h28 := (h11.down h14).down h23
    let h29 := ((h12.down h14).down h23).call h28
    let h32 := (h14.here).down h23
    let h42 := ((Live.append ((h17.down h14).down h23)).call (h28.call h32)).call (h29.call h24)
    let h46 := h10.every (h14.every (h23.every ((h29.call (((Live.cons (h22.down h23)).call h32).call h24)).is h42)))
    refine Live.solve (h5.lam ((h10.every (((h12.call h11).call (Live.nil h14)).is (Live.nil h17))).and h46)) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext m l
      induction l with
      | nil => exact (b m).symm
      | cons x l ih => rw [t,← ih];exact List.flatMap_cons
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => List.flatMap_cons⟩
  omega

theorem Live.replicate {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @List.replicate (A i)) (300000*(u0+1)) := by
  apply Live.bump
  · let h4 := (Area.nat.localize e).arr (zA.arr (zA.list))
    let h5 := h4.here
    let h6 := zA.down h4
    let h15 := h6.every ((((h5.down h6).call (Live.nat 0 h6.plus)).call (h6.here)).is (Live.nil (h6.down h6)))
    let h16 := Area.nat.localize h4.plus
    let h18 := h6.down h16
    let h19 := h18.here
    let h21 := (h5.down h16).down h18
    let h22 := (h16.here).down h18
    let h31 := ((Live.cons (h18.down h18)).call h19).call ((h21.call h22).call h19)
    refine Live.solve (h4.lam (h15.and (h16.every (h18.every (((h21.call (h22.succ)).call h19).is h31))))) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext n x
      induction n with
      | zero => exact (b x).symm
      | succ n ih => rw [t,← ih];exact List.replicate_succ
    rintro rfl
    exact ⟨fun _ => rfl,fun _ _ => List.replicate_succ⟩
  omega

theorem Built.range : Built (@List.range) (100000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.list)
    let h4 := h3.here
    let h7 := Area.nat.localize h3.plus
    let h10 := h7.here
    let h11 := h4.down h7
    let h14 := Area.nat.localize h7.plus
    let h22 := ((Live.append h14).call (h11.call h10)).call (((Live.cons h14).call h10).call (Live.nil h14))
    let h25 := ((h4.call (Live.nat 0 h3.plus)).is (Live.nil h7)).and (h7.every ((h11.call (h10.succ)).is h22))
    refine Live.close (Live.solve (h3.lam h25) ?_)
    intro _ f
    dsimp only
    constructor
    · rintro ⟨b,t⟩
      funext n
      induction n with
      | zero => exact List.range_zero.trans b.symm
      | succ n ih => rw [t,← ih];exact List.range_succ
    rintro rfl
    exact ⟨List.range_zero,fun _ => List.range_succ⟩
  decide
end
end Kinetic

/- KineticRamsey -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Increases : Built (@TreeColors.Increases) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h2 := h1.arr h1
    let h4 := Area.nat.localize h2.plus
    let h6 := Area.nat.localize h4.plus
    let h7 := h6.here
    let h8 := Built.lt.localize h6.plus
    let h9 := (h4.here).down h6
    let h13 := ((h2.here).down h4).down h6
    let h21 := h2.lam (h4.every (h6.every (((h8.call h9).call h7).imp ((h8.call (h13.call h9)).call (h13.call h7)))))
    exact Live.close h21
  decide
end
end Kinetic

/- KineticClosure -/
namespace Kinetic
open Classical
noncomputable section
universe u

theorem graphInj {x y : Nat → Signal} (e : graph x = graph y) (n) : x n = y n := by
  rw [← readGraph x n, e,readGraph y n]

def layerIn (w s : Signal) := assembled Nat (fun _ => w) s

theorem mappedIn {α : Type} [Code α] (f : Nat → α) (w : Signal)
    (p : ∀ x, has w (send (f x))) : layerIn w (send f) := by
  unfold layerIn assembled
  simp only [readApp]
  exact ⟨rfl,p⟩

theorem unmap {α : Type} [Code α] {s : Signal} (p : layerIn (field α) s) :
    ∃ f : Nat → α, send f = s := by
  let f (i : Nat) := choose (getField (α:=α) (p.2 i))
  exact ⟨f,(congrArg graph (funext (fun i : Nat => choose_spec (getField (α:=α) (p.2 i))))).trans p.1.symm⟩

theorem Trace.layer {ι : Sort u} {e x y : ι → Signal} {n m}
    (h : Trace e x n) (s : Trace e y m) :
    Tells e (fun i => layerIn (x i) (y i)) (n+3*m+100) := by
  let a := Area.nat.localize e
  have l := (s.wk (fun _ => Nat)).observe a.here.wire
  have f := Trace.tabulate (A:=fun _ => Nat) (f:=fun i k => look (y i) (send k)) a.wire l
  have t := Tells.collapse (A:=fun _ => Nat)
    (P:=fun i k => has (x i) (look (y i) (send k))) a.wire
    ((h.wk _).inside l)
  exact ((s.measure f).both t).grow (by omega)

theorem Area.closure {α : Type} [Code α] {P : Signal → Prop} {n}
    (b : P (field α)) (h : ∀ w, P w → ∀ x : α, has w (send x))
    (r : Tells id P n) : Area α (n+30) := by
  let e := fun _ : Unit => digit 0
  let V := PSigma (fun _ : Unit => Signal)
  let W := PSigma (fun _ : V => Signal)
  let s := Trace.input e
  let w := Trace.input (extend e)
  have v := w.after (r.lit.pull (fun i : W => i.2))
  have y := Tells.ifThen (p:=fun i : W => P i.2) v (w.inside s.relay)
  apply (y.forallWire.toPort.eq ?_).grow (by omega)
  intro i
  unfold field spread
  apply congrArg port
  funext t
  apply propext
  exact ⟨fun a => getField (α:=α) (a _ b),fun ⟨x,u⟩ w g => u ▸ h w g x⟩
end
end Kinetic

/- KineticExpressions -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Paint_Machine_Expr

def encode : TreeColors.Machine.Expr → Signal
  | .zero => pair (digit 0) (digit 0)
  | .x => pair (digit 1) (digit 0)
  | .y => pair (digit 2) (digit 0)
  | .z => pair (digit 3) (digit 0)
  | .inc x0 => pair (digit 4) (pair (encode x0) (digit 0))
  | .dec x0 => pair (digit 5) (pair (encode x0) (digit 0))
  | .mul x0 x1 => pair (digit 6) (pair (encode x0) (pair (encode x1) (digit 0)))
  | .test x0 x1 x2 => pair (digit 7) (pair (encode x0) (pair (encode x1) (pair (encode x2) (digit 0))))
  | .call x0 x1 x2 => pair (digit 8) (pair (encode x0) (pair (encode x1) (pair (encode x2) (digit 0))))

theorem unstamp {lft rgt : TreeColors.Machine.Expr} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | zero =>
    cases rgt with
    | zero =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | x =>
    cases rgt with
    | x =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | y =>
    cases rgt with
    | y =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | z =>
    cases rgt with
    | z =>
      rfl
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | inc x0 ih0 =>
    cases rgt with
    | inc x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | dec x0 ih0 =>
    cases rgt with
    | dec x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | mul x0 x1 ih0 ih1 =>
    cases rgt with
    | mul x0b x1b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      rw [h0, h1]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | test x0 x1 x2 ih0 ih1 ih2 =>
    cases rgt with
    | test x0b x1b x2b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := ih2 (pairEq.mp q).1
      rw [h0, h1, h2]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | call x0 x1 x2 ih0 ih1 ih2 =>
    cases rgt with
    | call x0b x1b x2b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := ih0 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := ih1 (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := ih2 (pairEq.mp q).1
      rw [h0, h1, h2]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code TreeColors.Machine.Expr := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (has w (pair (digit 0) (digit 0))) ∧
  (has w (pair (digit 1) (digit 0))) ∧
  (has w (pair (digit 2) (digit 0))) ∧
  (has w (pair (digit 3) (digit 0))) ∧
  (∀ x0, has w x0 → has w (pair (digit 4) (pair x0 (digit 0)))) ∧
  (∀ x0, has w x0 → has w (pair (digit 5) (pair x0 (digit 0)))) ∧
  (∀ x0 x1, has w x0 → has w x1 → has w (pair (digit 6) (pair x0 (pair x1 (digit 0))))) ∧
  (∀ x0 x1 x2, has w x0 → has w x1 → has w x2 → has w (pair (digit 7) (pair x0 (pair x1 (pair x2 (digit 0)))))) ∧
  (∀ x0 x1 x2, has w x0 → has w x1 → has w x2 → has w (pair (digit 8) (pair x0 (pair x1 (pair x2 (digit 0))))))

theorem correct : stable (field TreeColors.Machine.Expr) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact sent TreeColors.Machine.Expr.zero
  · exact sent TreeColors.Machine.Expr.x
  · exact sent TreeColors.Machine.Expr.y
  · exact sent TreeColors.Machine.Expr.z
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    exact sent (TreeColors.Machine.Expr.inc x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    exact sent (TreeColors.Machine.Expr.dec x0b)
  · intro x0 x1 h0 h1
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
    exact sent (TreeColors.Machine.Expr.mul x0b x1b)
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h2
    exact sent (TreeColors.Machine.Expr.test x0b x1b x2b)
  · intro x0 x1 x2 h0 h1 h2
    obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
    obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
    obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h2
    exact sent (TreeColors.Machine.Expr.call x0b x1b x2b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Machine.Expr, has w (send val) := by
  rintro w ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8⟩ val
  induction val with
  | zero => exact p0
  | x => exact p1
  | y => exact p2
  | z => exact p3
  | inc x0 ih0 => exact p4 _ ih0
  | dec x0 ih0 => exact p5 _ ih0
  | mul x0 x1 ih0 ih1 => exact p6 _ _ ih0 ih1
  | test x0 x1 x2 ih0 ih1 ih2 => exact p7 _ _ _ ih0 ih1 ih2
  | call x0 x1 x2 ih0 ih1 ih2 => exact p8 _ _ _ ih0 ih1 ih2

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h1 := Trace.source (fun s : Signal => s)
    let h2 := Trace.zero (fun s : Signal => s)
    let h11 := h1.relay
    let h12 := Trace.input (fun s : Signal => s)
    let h14 := h12.pair (Trace.zero (extend (fun s : Signal => s)))
    let h17 := h11.inside h12
    let h19 := (h17.ifThen (h11.inside ((Trace.digit 4 (extend (fun s : Signal => s))).pair h14))).forallWire
    let h23 := (h17.ifThen (h11.inside ((Trace.digit 5 (extend (fun s : Signal => s))).pair h14))).forallWire
    let h24 := h11.relay
    let h25 := h12.relay
    let h26 := Trace.input (extend (fun s : Signal => s))
    let h29 := h25.pair (h26.pair (Trace.zero (extend (extend (fun s : Signal => s)))))
    let h33 := (h24.inside h26).ifThen (h24.inside ((Trace.digit 6 (extend (extend (fun s : Signal => s)))).pair h29))
    let h38 := h24.relay
    let h39 := h25.relay
    let h40 := h26.relay
    let h41 := Trace.input (extend (extend (fun s : Signal => s)))
    let h45 := h39.pair (h40.pair (h41.pair (Trace.zero (extend (extend (extend (fun s : Signal => s)))))))
    let h48 := h38.inside h41
    let h49 := h48.ifThen (h38.inside ((Trace.digit 7 (extend (extend (extend (fun s : Signal => s))))).pair h45))
    let h50 := h38.inside h40
    let h52 := h38.inside h39
    let h59 := h48.ifThen (h38.inside ((Trace.digit 8 (extend (extend (extend (fun s : Signal => s))))).pair h45))
    let h64 := (((h52.ifThen (h50.ifThen h59)).forallWire).forallWire).forallWire
    let h65 := ((((h52.ifThen (h50.ifThen h49)).forallWire).forallWire).forallWire).both h64
    let h68 := h19.both (h23.both (((((h24.inside h25).ifThen h33).forallWire).forallWire).both h65))
    let h69 := (h1.inside ((Trace.digit 3 (fun s : Signal => s)).pair h2)).both h68
    let h70 := (h1.inside ((Trace.digit 2 (fun s : Signal => s)).pair h2)).both h69
    let h71 := (h1.inside ((Trace.digit 1 (fun s : Signal => s)).pair h2)).both h70
    exact ((h1.inside ((Trace.digit 0 (fun s : Signal => s)).pair h2)).both h71)
  decide
end Paint_Machine_Expr

theorem Area.sim_Machine_Expr : Area TreeColors.Machine.Expr 20000 :=
  Area.closure Paint_Machine_Expr.correct Paint_Machine_Expr.covered Paint_Machine_Expr.check

theorem Built.sim_Machine_Expr_zero : Built TreeColors.Machine.Expr.zero 10000000 := by
  apply Built.grow
  · exact (Trace.digit 0 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_x : Built TreeColors.Machine.Expr.x 10000000 := by
  apply Built.grow
  · exact (Trace.digit 1 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_y : Built TreeColors.Machine.Expr.y 10000000 := by
  apply Built.grow
  · exact (Trace.digit 2 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_z : Built TreeColors.Machine.Expr.z 10000000 := by
  apply Built.grow
  · exact (Trace.digit 3 _).pair (Trace.zero _)
  decide

theorem Built.sim_Machine_Expr_inc : Built TreeColors.Machine.Expr.inc 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 4 _).pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Machine_Expr_dec : Built TreeColors.Machine.Expr.dec 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 5 _).pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Machine_Expr_mul : Built TreeColors.Machine.Expr.mul 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 6 _).pair (((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _)))
  decide

theorem Built.sim_Machine_Expr_test : Built TreeColors.Machine.Expr.test 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 7 _).pair ((((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair (((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))))
  decide

theorem Built.sim_Machine_Expr_call : Built TreeColors.Machine.Expr.call 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    apply Routed.abs Area.sim_Machine_Expr
    exact (Trace.digit 8 _).pair ((((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair (((Routed.var _ TreeColors.Machine.Expr).wk TreeColors.Machine.Expr).trace.pair ((Routed.var _ TreeColors.Machine.Expr).trace.pair (Trace.zero _))))
  decide
end
end Kinetic

/- KineticPrograms -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Machine_cost : Built (@TreeColors.Machine.cost) (1000000000) := by
  apply Built.grow
  · let h2 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := (Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)).arr h2
    let h4 := h3.here
    let h7 := Live.nat 1 h3.plus
    let h18 := Area.sim_Machine_Expr.localize h3.plus
    let h19 := h18.here
    let h20 := h4.down h18
    let h28 := ((Built.add.localize h18.plus).call (h20.call h19)).call (Live.nat 1 h18.plus)
    let h36 := Area.sim_Machine_Expr.localize h18.plus
    let h37 := h36.here
    let h38 := h20.down h36
    let h40 := h19.down h36
    let h44 := Built.add.localize h36.plus
    let h51 := (h44.call ((h44.call (h38.call h40)).call (h38.call h37))).call (Live.nat 1 h36.plus)
    let h53 := h36.every ((h38.call (((Built.sim_Machine_Expr_mul.localize h36.plus).call h40).call h37)).is h51)
    let h55 := Area.sim_Machine_Expr.localize h36.plus
    let h56 := h55.here
    let h57 := h38.down h55
    let h59 := h40.down h55
    let h61 := h37.down h55
    let h65 := Built.add.localize h55.plus
    let h74 := Live.nat 1 h55.plus
    let h75 := (h65.call ((h65.call ((h65.call (h57.call h59)).call (h57.call h61))).call (h57.call h56))).call h74
    let h76 := (h57.call ((((Built.sim_Machine_Expr_test.localize h55.plus).call h59).call h61).call h56)).is h75
    let h85 := (h57.call ((((Built.sim_Machine_Expr_call.localize h55.plus).call h59).call h61).call h56)).is h75
    let h89 := (h18.every (h36.every (h55.every h76))).and (h18.every (h36.every (h55.every h85)))
    let h90 := (h18.every h53).and h89
    let h91 := (h18.every ((h20.call ((Built.sim_Machine_Expr_dec.localize h18.plus).call h19)).is h28)).and h90
    let h92 := (h18.every ((h20.call ((Built.sim_Machine_Expr_inc.localize h18.plus).call h19)).is h28)).and h91
    let h93 := ((h4.call (Built.sim_Machine_Expr_z.localize h3.plus)).is h7).and h92
    let h94 := ((h4.call (Built.sim_Machine_Expr_y.localize h3.plus)).is h7).and h93
    let h95 := ((h4.call (Built.sim_Machine_Expr_x.localize h3.plus)).is h7).and h94
    refine Live.close (Live.solve (h3.lam (((h4.call (Built.sim_Machine_Expr_zero.localize h3.plus)).is h7).and h95)) ?_)
    intro _ f
    try dsimp only
    constructor
    · rintro ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8⟩
      funext val
      induction val with
      | zero => rw [TreeColors.Machine.cost.eq_1, z0]
      | x => rw [TreeColors.Machine.cost.eq_2, z1]
      | y => rw [TreeColors.Machine.cost.eq_3, z2]
      | z => rw [TreeColors.Machine.cost.eq_4, z3]
      | inc b0 i0 => rw [TreeColors.Machine.cost.eq_5, z4, i0]
      | dec b0 i0 => rw [TreeColors.Machine.cost.eq_6, z5, i0]
      | mul b0 b1 i0 i1 => rw [TreeColors.Machine.cost.eq_7, z6, i0, i1]; rfl
      | test b0 b1 b2 i0 i1 i2 => rw [TreeColors.Machine.cost.eq_8, z7, i0, i1, i2]; rfl
      | call b0 b1 b2 i0 i1 i2 => rw [TreeColors.Machine.cost.eq_9, z8, i0, i1, i2]; rfl
    rintro rfl
    exact ⟨@TreeColors.Machine.cost.eq_1,@TreeColors.Machine.cost.eq_2,@TreeColors.Machine.cost.eq_3,@TreeColors.Machine.cost.eq_4,@TreeColors.Machine.cost.eq_5,@TreeColors.Machine.cost.eq_6,@TreeColors.Machine.cost.eq_7,@TreeColors.Machine.cost.eq_8,@TreeColors.Machine.cost.eq_9⟩
  decide

theorem Built.sim_Machine_Eval : Built (@TreeColors.Machine.Eval) (10000000000) := by
  apply Built.grow
  · let h1 := Area.sim_Machine_Expr.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Machine_Expr.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h14 := Area.nat.localize h11.plus
    let h19 := h14.arr (h14.arr (h14.arr (h14.arr (Area.prop.localize h11.plus))))
    let h20 := (Area.sim_Machine_Expr.localize h11.plus).arr h19
    let h21 := h20.here
    let h22 := Area.nat.localize h20.plus
    let h24 := Area.nat.localize h22.plus
    let h26 := Area.nat.localize h24.plus
    let h27 := h26.here
    let h30 := ((h21.down h22).down h24).down h26
    let h34 := ((h22.here).down h24).down h26
    let h36 := (h24.here).down h26
    let h39 := Live.nat 0 h26.plus
    let h40 := ((((h30.call (Built.sim_Machine_Expr_zero.localize h26.plus)).call h34).call h36).call h27).call h39
    let h49 := ((((h30.call (Built.sim_Machine_Expr_x.localize h26.plus)).call h34).call h36).call h27).call h34
    let h58 := ((((h30.call (Built.sim_Machine_Expr_y.localize h26.plus)).call h34).call h36).call h27).call h36
    let h67 := ((((h30.call (Built.sim_Machine_Expr_z.localize h26.plus)).call h34).call h36).call h27).call h27
    let h71 := Area.sim_Machine_Expr.localize h20.plus
    let h72 := h71.here
    let h73 := Area.nat.localize h71.plus
    let h75 := Area.nat.localize h73.plus
    let h77 := Area.nat.localize h75.plus
    let h79 := Area.nat.localize h77.plus
    let h80 := h79.here
    let h81 := h21.down h71
    let h85 := (((h81.down h73).down h75).down h77).down h79
    let h89 := (((h72.down h73).down h75).down h77).down h79
    let h93 := (((h73.here).down h75).down h77).down h79
    let h96 := ((h75.here).down h77).down h79
    let h98 := (h77.here).down h79
    let h100 := ((((h85.call h89).call h93).call h96).call h98).call h80
    let h106 := (((h85.call ((Built.sim_Machine_Expr_inc.localize h79.plus).call h89)).call h93).call h96).call h98
    let h109 := Live.nat 1 h79.plus
    let h114 := h77.every (h79.every (h100.imp (h106.call (((Built.add.localize h79.plus).call h80).call h109))))
    let h123 := (((h85.call ((Built.sim_Machine_Expr_dec.localize h79.plus).call h89)).call h93).call h96).call h98
    let h130 := h77.every (h79.every (h100.imp (h123.call (((Built.sub.localize h79.plus).call h80).call h109))))
    let h134 := Area.sim_Machine_Expr.localize h71.plus
    let h135 := h134.here
    let h136 := Area.nat.localize h134.plus
    let h138 := Area.nat.localize h136.plus
    let h140 := Area.nat.localize h138.plus
    let h142 := Area.nat.localize h140.plus
    let h144 := Area.nat.localize h142.plus
    let h145 := h144.here
    let h146 := h81.down h134
    let h151 := ((((h146.down h136).down h138).down h140).down h142).down h144
    let h152 := h72.down h134
    let h157 := ((((h152.down h136).down h138).down h140).down h142).down h144
    let h162 := ((((h136.here).down h138).down h140).down h142).down h144
    let h166 := (((h138.here).down h140).down h142).down h144
    let h169 := ((h140.here).down h142).down h144
    let h171 := (h142.here).down h144
    let h177 := ((((h135.down h136).down h138).down h140).down h142).down h144
    let h187 := (h151.call (((Built.sim_Machine_Expr_mul.localize h144.plus).call h157).call h177)).call h162
    let h193 := ((h187.call h166).call h169).call (((Built.mul.localize h144.plus).call h171).call h145)
    let h194 := (((((h151.call h177).call h162).call h166).call h169).call h145).imp h193
    let h197 := h142.every (h144.every ((((((h151.call h157).call h162).call h166).call h169).call h171).imp h194))
    let h203 := Area.sim_Machine_Expr.localize h134.plus
    let h205 := Area.nat.localize h203.plus
    let h207 := Area.nat.localize h205.plus
    let h209 := Area.nat.localize h207.plus
    let h211 := Area.nat.localize h209.plus
    let h212 := h211.here
    let h217 := ((((h146.down h203).down h205).down h207).down h209).down h211
    let h222 := ((((h152.down h203).down h205).down h207).down h209).down h211
    let h226 := (((h205.here).down h207).down h209).down h211
    let h229 := ((h207.here).down h209).down h211
    let h231 := (h209.here).down h211
    let h239 := ((((h135.down h203).down h205).down h207).down h209).down h211
    let h251 := ((((h203.here).down h205).down h207).down h209).down h211
    let h253 := h217.call ((((Built.sim_Machine_Expr_test.localize h211.plus).call h222).call h239).call h251)
    let h257 := (((h253.call h226).call h229).call h231).call h212
    let h258 := (((((h217.call h239).call h226).call h229).call h231).call h212).imp h257
    let h259 := (((((h217.call h222).call h226).call h229).call h231).call (Live.nat 0 h211.plus)).imp h258
    let h266 := h71.every (h134.every (h203.every (h205.every (h207.every (h209.every (h211.every h259))))))
    let h267 := Area.nat.localize h211.plus
    let h268 := h267.here
    let h269 := h217.down h267
    let h270 := h222.down h267
    let h272 := h226.down h267
    let h274 := h229.down h267
    let h276 := h231.down h267
    let h281 := ((Built.add.localize h267.plus).call h268).call (Live.nat 1 h267.plus)
    let h283 := h251.down h267
    let h288 := h212.down h267
    let h292 := h239.down h267
    let h295 := h269.call ((((Built.sim_Machine_Expr_test.localize h267.plus).call h270).call h292).call h283)
    let h299 := (((h295.call h272).call h274).call h276).call h288
    let h300 := (((((h269.call h283).call h272).call h274).call h276).call h288).imp h299
    let h303 := h211.every (h267.every ((((((h269.call h270).call h272).call h274).call h276).call h281).imp h300))
    let h310 := Area.nat.localize h267.plus
    let h312 := Area.nat.localize h310.plus
    let h313 := h312.here
    let h315 := (h269.down h310).down h312
    let h317 := (h270.down h310).down h312
    let h320 := (h272.down h310).down h312
    let h323 := (h274.down h310).down h312
    let h326 := (h276.down h310).down h312
    let h329 := (h288.down h310).down h312
    let h332 := (h292.down h310).down h312
    let h338 := (h268.down h310).down h312
    let h341 := (h283.down h310).down h312
    let h346 := (h310.here).down h312
    let h355 := ((((((((h1.here).down h3).down h5).down h7).down h9).down h11).down h20).down h71).down h134
    let h363 := (((((((h355.down h203).down h205).down h207).down h209).down h211).down h267).down h310).down h312
    let h373 := h315.call ((((Built.sim_Machine_Expr_call.localize h312.plus).call h317).call h332).call h341)
    let h377 := (((h373.call h320).call h323).call h326).call h313
    let h378 := (((((h315.call h363).call h329).call h338).call h346).call h313).imp h377
    let h379 := (((((h315.call h341).call h320).call h323).call h326).call h346).imp h378
    let h380 := (((((h315.call h332).call h320).call h323).call h326).call h338).imp h379
    let h383 := h310.every (h312.every ((((((h315.call h317).call h320).call h323).call h326).call h329).imp h380))
    let h390 := h134.every (h203.every (h205.every (h207.every (h209.every (h211.every (h267.every h383))))))
    let h401 := ((((h5.here).down h7).down h9).down h11).down h20
    let h405 := (((h7.here).down h9).down h11).down h20
    let h406 := ((h21.call ((((((h3.here).down h5).down h7).down h9).down h11).down h20)).call h401).call h405
    let h412 := (h71.every h390).imp ((h406.call (((h9.here).down h11).down h20)).call ((h11.here).down h20))
    let h414 := h266.imp ((h71.every (h134.every (h203.every (h205.every (h207.every (h209.every h303)))))).imp h412)
    let h415 := (h71.every (h134.every (h136.every (h138.every (h140.every h197))))).imp h414
    let h417 := (h71.every (h73.every (h75.every h114))).imp ((h71.every (h73.every (h75.every h130))).imp h415)
    let h419 := (h22.every (h24.every (h26.every h58))).imp ((h22.every (h24.every (h26.every h67))).imp h417)
    let h421 := (h22.every (h24.every (h26.every h40))).imp ((h22.every (h24.every (h26.every h49))).imp h419)
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.lam (h7.lam (h9.lam (h11.lam (h20.every h421))))))) ?_)
    intro _
    funext b0 b1 b2 b3 b4 b5
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Machine.Eval b0) (@TreeColors.Machine.Eval.lit b0) (@TreeColors.Machine.Eval.vx b0)
        (@TreeColors.Machine.Eval.vy b0) (@TreeColors.Machine.Eval.vz b0) (@TreeColors.Machine.Eval.up b0)
        (@TreeColors.Machine.Eval.down b0) (@TreeColors.Machine.Eval.product b0) (@TreeColors.Machine.Eval.yes
        b0) (@TreeColors.Machine.Eval.no b0) (@TreeColors.Machine.Eval.run b0)
    intro m r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    induction m with
    | @lit x0 x1 x2 => exact h0 x0 x1 x2
    | @vx x0 x1 x2 => exact h1 x0 x1 x2
    | @vy x0 x1 x2 => exact h2 x0 x1 x2
    | @vz x0 x1 x2 => exact h3 x0 x1 x2
    | @up x0 x1 x2 x3 x4 _x5 ih0 => exact h4 x0 x1 x2 x3 x4 ih0
    | @down x0 x1 x2 x3 x4 _x5 ih0 => exact h5 x0 x1 x2 x3 x4 ih0
    | @product x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h6 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
    | @yes x0 x1 x2 x3 x4 x5 x6 _x7 _x8 ih0 ih1 => exact h7 x0 x1 x2 x3 x4 x5 x6 ih0 ih1
    | @no x0 x1 x2 x3 x4 x5 x6 x7 _x8 _x9 ih0 ih1 => exact h8 x0 x1 x2 x3 x4 x5 x6 x7 ih0 ih1
    | @run x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 _x10 _x11 _x12 _x13 ih0 ih1 ih2 ih3 => exact h9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 ih0 ih1 ih2 ih3
  decide
end
end Kinetic

/- KineticBoolean -/
namespace Kinetic
open Classical
noncomputable section

theorem Built.less : Built (fun x y : Nat => x < y) 4000 := Built.lt

theorem Built.upto : Built (fun x y : Nat => x ≤ y) 3000 := Built.le

theorem Built.max : Built (@Max.max Nat _) 9000 := by
  apply Built.grow
  · apply Built.transfer (a:=fun x y : Nat => if x ≤ y then y else x)
    · apply Routed.abs Area.nat
      apply Routed.abs Area.nat
      exact ((((Built.upto.here _).ap ((Routed.var _ Nat).wk Nat)).ap
        (Routed.var _ Nat)).ite (Routed.var _ Nat) ((Routed.var _ Nat).wk Nat))
    funext x y
    exact Nat.max_def.symm
  decide
end
end Kinetic

/- KineticMachines -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Paint_Scan_Box

def encode : TreeColors.Scan.Box → Signal
  | .mk x0 x1 x2 x3 => pair (digit 0) (pair (send x0) (pair (send x1) (pair (send x2) (pair (send x3) (digit 0)))))

theorem unstamp {lft rgt : TreeColors.Scan.Box} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | mk x0 x1 x2 x3 =>
    cases rgt with
    | mk x0b x1b x2b x3b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h1 : x1 = x1b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h2 : x2 = x2b := Code.exact (pairEq.mp q).1
      have q := (pairEq.mp q).2
      have h3 : x3 = x3b := Code.exact (pairEq.mp q).1
      rw [h0, h1, h2, h3]

instance : Code TreeColors.Scan.Box := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0 x1 x2 x3, has (field TreeColors.Machine.Expr) x0 → has (field TreeColors.Machine.Expr) x1 → has (field TreeColors.Machine.Expr) x2 → has (field TreeColors.Machine.Expr) x3 → has w (pair (digit 0) (pair x0 (pair x1 (pair x2 (pair x3 (digit 0)))))))

theorem correct : stable (field TreeColors.Scan.Box) := by
  intro x0 x1 x2 x3 h0 h1 h2 h3
  obtain ⟨x0b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h0
  obtain ⟨x1b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h1
  obtain ⟨x2b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h2
  obtain ⟨x3b,rfl⟩ := getField (α:=TreeColors.Machine.Expr) h3
  exact sent (TreeColors.Scan.Box.mk x0b x1b x2b x3b)

theorem covered : ∀ w, stable w → ∀ val : TreeColors.Scan.Box, has w (send val) := by
  rintro w p0 val
  induction val with
  | mk x0 x1 x2 x3 => exact p0 _ _ _ _ (sent x0) (sent x1) (sent x2) (sent x3)

theorem check : Tells id stable 119970 := by
  apply Tells.grow
  · let h12 := (((Trace.input (fun s : Signal => s)).relay).relay).relay
    let h13 := ((Trace.input (extend (fun s : Signal => s))).relay).relay
    let h14 := (Trace.input (extend (extend (fun s : Signal => s)))).relay
    let h15 := Trace.input (extend (extend (extend (fun s : Signal => s))))
    let h19 := h13.pair (h14.pair (h15.pair (Trace.zero (extend (extend (extend (extend (fun s : Signal => s))))))))
    let h21 := (Trace.digit 0 (extend (extend (extend (extend (fun s : Signal => s)))))).pair (h12.pair h19)
    let h23 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h15
    let h24 := h23.ifThen ((((((Trace.source (fun s : Signal => s)).relay).relay).relay).relay).inside h21)
    let h25 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h14
    let h27 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h13
    let h29 := (Area.sim_Machine_Expr.trace (extend (extend (extend (extend (fun s : Signal => s)))))).inside h12
    exact (((((h29.ifThen (h27.ifThen (h25.ifThen h24))).forallWire).forallWire).forallWire).forallWire)
  decide
end Paint_Scan_Box

theorem Area.sim_Scan_Box : Area TreeColors.Scan.Box 120000 :=
  Area.closure Paint_Scan_Box.correct Paint_Scan_Box.covered Paint_Scan_Box.check
end
end Kinetic

/- KineticSlots -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem Built.sim_Scan_Box_p : Built TreeColors.Scan.Box.p 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (Paint_Scan_Box.encode (.mk _ _ _ _))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide

theorem Built.sim_Scan_Box_e : Built TreeColors.Scan.Box.e 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (right (Paint_Scan_Box.encode (.mk _ _ _ _)))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide

theorem Built.sim_Scan_Box_q : Built TreeColors.Scan.Box.q 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.r.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (right (right (Paint_Scan_Box.encode (.mk _ _ _ _))))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide

theorem Built.sim_Scan_Box_d : Built TreeColors.Scan.Box.d 3000000 := by
  apply Built.grow
  · apply Routed.abs Area.sim_Scan_Box
    apply ((Routed.var _ TreeColors.Scan.Box).trace.r.r.r.r.l).eq
    rintro ⟨_,a⟩
    cases a
    change left (right (right (right (right (Paint_Scan_Box.encode (.mk _ _ _ _)))))) = _
    simp only [Paint_Scan_Box.encode,rightPair,leftPair]
  decide
end
end Kinetic

/- KineticDecisions -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Scan_Size : Built (@TreeColors.Scan.Size) (100000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.sim_Scan_Box.localize h1.plus
    let h4 := h3.here
    let h5 := Built.upto.localize h3.plus
    let h6 := Built.add.localize h3.plus
    let h7 := Built.sim_Machine_cost.localize h3.plus
    let h14 := h7.call ((Built.sim_Scan_Box_e.localize h3.plus).call h4)
    let h17 := (h1.here).down h3
    let h18 := (h5.call ((h6.call (h7.call ((Built.sim_Scan_Box_p.localize h3.plus).call h4))).call h14)).call h17
    let h25 := h7.call ((Built.sim_Scan_Box_d.localize h3.plus).call h4)
    let h28 := (h5.call ((h6.call (h7.call ((Built.sim_Scan_Box_q.localize h3.plus).call h4))).call h25)).call h17
    exact Live.close (h1.lam (h3.lam (h18.and h28)))
  decide
end
end Kinetic

/- KineticHydras -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Live.sim_repeatOp {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.repeatOp (A i)) (500*u0+10000) := by
  apply Live.bump
  · let h1 := zA.arr zA
    let h4 := h1.arr ((Area.nat.localize e).arr h1)
    let h6 := zA.down h4
    let h7 := h6.arr h6
    let h9 := h6.down h7
    let h10 := h9.here
    let h12 := ((h4.here).down h7).down h9
    let h13 := (h7.here).down h9
    let h21 := Area.nat.localize h9.plus
    let h22 := h21.here
    let h24 := h13.down h21
    let h25 := (h12.down h21).call h24
    let h28 := h10.down h21
    let h35 := h9.every (h21.every (((h25.call (h22.succ)).call h28).is (h24.call ((h25.call h22).call h28))))
    let h37 := (h7.every (h9.every ((((h12.call h13).call (Live.nat 0 h9.plus)).call h10).is h10))).and (h7.every h35)
    refine Live.solve (h4.lam h37) ?_
    intro i f
    dsimp only
    constructor
    · rintro ⟨z,s⟩
      funext u n a
      induction n with
      | zero => exact (z _ _).symm
      | succ n ih => rw [TreeColors.repeatOp,s,ih]
    rintro rfl
    exact ⟨@TreeColors.repeatOp.eq_1 (A i),@TreeColors.repeatOp.eq_2 (A i)⟩
  omega
end
end Kinetic

/- KineticRewrite -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem Live.sim_Rewrite_Path {ι : Sort v} {e : ι → Signal} {A : ι → Type} [∀ i, Code (A i)] {u0 : Nat} (zA : Zone e A u0) :
    Live e (fun i => @TreeColors.Rewrite.Path (A i)) (100000*u0 + 100000) := by
  apply Live.bump
  · let h3 := zA.arr (zA.arr (Area.prop.localize e))
    let h5 := Area.nat.localize h3.plus
    let h8 := (zA.down h3).down h5
    let h10 := h8.down h8
    let h13 := h10.down h10
    let h17 := (Area.nat.localize h10.plus).arr (h13.arr (h13.arr (Area.prop.localize h10.plus)))
    let h18 := h17.here
    let h19 := h13.down h17
    let h20 := h19.here
    let h27 := Area.nat.localize h17.plus
    let h29 := h19.down h27
    let h31 := h29.down h29
    let h33 := h31.down h31
    let h34 := h33.here
    let h42 := ((((((((h3.here).down h5).down h8).down h10).down h17).down h27).down h29).down h31).down h33
    let h44 := ((h29.here).down h31).down h33
    let h46 := (h31.here).down h33
    let h51 := (((h18.down h27).down h29).down h31).down h33
    let h54 := (((h27.here).down h29).down h31).down h33
    let h64 := ((h51.call (((Built.add.localize h33.plus).call h54).call (Live.nat 1 h33.plus))).call h44).call h34
    let h68 := h31.every (h33.every (((h42.call h44).call h46).imp ((((h51.call h54).call h46).call h34).imp h64)))
    let h78 := (h10.here).down h17
    let h79 := ((h18.call ((((h5.here).down h8).down h10).down h17)).call (((h8.here).down h10).down h17)).call h78
    let h80 := (h27.every (h29.every h68)).imp h79
    let h82 := h17.every ((h19.every ((((h18.down h19).call (Live.nat 0 h19.plus)).call h20).call h20)).imp h80)
    refine Live.congr (h3.lam (h5.lam (h8.lam (h10.lam h82)))) ?_
    intro i
    funext b1 b2 b3 b4
    apply propext
    dsimp only
    constructor
    · intro m
      exact m (@TreeColors.Rewrite.Path (A i) b1) (@TreeColors.Rewrite.Path.stay (A i) b1)
        (@TreeColors.Rewrite.Path.via (A i) b1)
    intro m r h0 h1
    induction m with
    | @stay x0 => exact h0 x0
    | @via x0 x1 x2 x3 x4 _x5 ih0 => exact h1 x0 x1 x2 x3 x4 ih0
  omega
end
end Kinetic

/- KineticPairs -/
namespace Kinetic
open Classical
noncomputable section
universe u

instance {A B : Type} [Code A] [Code B] : Code (A × B) where
  send p := pair (send p.1) (send p.2)
  exact h := Prod.ext (Code.exact (pairEq.mp h).1) (Code.exact (pairEq.mp h).2)

theorem pairsInside (A B : Type) [Code A] [Code B] :
    port (fun s => ∃ x y, has (field A) x ∧ has (field B) y ∧ pair x y = s) = field (A × B) := by
  unfold field spread
  apply congrArg port
  funext s
  apply propext
  constructor
  · rintro ⟨a,b,h,g,rfl⟩
    obtain ⟨x,rfl⟩ := getField (α:=A) h
    obtain ⟨y,rfl⟩ := getField (α:=B) g
    exact ⟨(x,y),rfl⟩
  rintro ⟨⟨x,y⟩,rfl⟩
  exact ⟨_,_,sent x,sent y,rfl⟩
variable {ι : Sort u} {e : ι → Signal} {A B : ι → Type}
  [ca : ∀ i, Code (A i)] [cb : ∀ i, Code (B i)] {n m : Nat}

theorem Zone.prod (h : Zone e A n) (g : Zone e B m) :
    Zone e (fun i => A i × B i) (n+m+70) := by
  let s := Trace.input e
  let x := Trace.input (extend e)
  let y := Trace.input (extend (extend e))
  have r := ((h.wire.relay.relay.relay.inside x.relay).both
    ((g.wire.relay.relay.relay.inside y).both ((x.relay.pair y).measure s.relay.relay)))
  exact (r.existsWire.existsWire.toPort.eq (y:=fun i => field (A i × B i))
    (fun i => pairsInside (A i) (B i))).grow (by omega)

theorem Live.paired (h : Zone e A n) (g : Zone e B m) :
    Live e (fun i => @Prod.mk (A i) (B i)) (n+m+16) := by
  have z := g.down h
  have q : Live (line (line e A) (fun i => B i.1))
      (fun j => (j.1.2,j.2)) 5 := (h.here.down z).wire.pair z.here.wire
  exact (h.lam (z.lam q)).bump (by omega)

theorem Live.fst (h : Zone e A n) (g : Zone e B m) :
    Live e (fun i => @Prod.fst (A i) (B i)) (n+m+80) := by
  let z := h.prod g
  have t : Live (line e (fun i => A i × B i)) (fun j => j.2.1) 2 :=
    z.here.wire.l.eq fun _ => leftPair _ _
  exact (z.lam t).bump (by omega)

theorem Live.snd (h : Zone e A n) (g : Zone e B m) :
    Live e (fun i => @Prod.snd (A i) (B i)) (n+m+80) := by
  let z := h.prod g
  have t : Live (line e (fun i => A i × B i)) (fun j => j.2.2) 2 :=
    z.here.wire.r.eq fun _ => rightPair _ _
  exact (z.lam t).bump (by omega)
end
end Kinetic

/- KineticAlphabet -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.sim_Alphabet_pair : Built (@TreeColors.Alphabet.pair) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Built.add.localize h3.plus
    let h7 := (h1.here).down h3
    let h9 := (h5.call h7).call (h3.here)
    let h15 := Live.nat 1 h3.plus
    let h17 := h3.lam ((h5.call ((h5.call (((Built.mul.localize h3.plus).call h9).call h9)).call h7)).call h15)
    exact Live.close (h1.lam h17)
  decide
end
end Kinetic

/- KineticSigned -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Paint_Int

def encode : Int → Signal
  | .ofNat x0 => pair (digit 0) (pair (send x0) (digit 0))
  | .negSucc x0 => pair (digit 1) (pair (send x0) (digit 0))

theorem unstamp {lft rgt : Int} (e : encode lft = encode rgt) : lft = rgt := by
  induction lft generalizing rgt with
  | ofNat x0 =>
    cases rgt with
    | ofNat x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction
  | negSucc x0 =>
    cases rgt with
    | negSucc x0b =>
      rw [encode,encode] at e
      have q := (pairEq.mp e).2
      have h0 : x0 = x0b := Code.exact (pairEq.mp q).1
      rw [h0]
    | _ =>
      rw [encode,encode] at e
      have ne := digitEq.mp (pairEq.mp e).1
      contradiction

instance : Code Int := ⟨encode,fun h => unstamp h⟩

def stable (w : Signal) :=
  (∀ x0, has (field Nat) x0 → has w (pair (digit 0) (pair x0 (digit 0)))) ∧
  (∀ x0, has (field Nat) x0 → has w (pair (digit 1) (pair x0 (digit 0))))

theorem correct : stable (field Int) := by
  refine ⟨?_,?_⟩
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (Int.ofNat x0b)
  · intro x0 h0
    obtain ⟨x0b,rfl⟩ := getField (α:=Nat) h0
    exact sent (Int.negSucc x0b)

theorem covered : ∀ w, stable w → ∀ val : Int, has w (send val) := by
  rintro w ⟨p0,p1⟩ val
  induction val with
  | ofNat x0 => exact p0 _ (sent x0)
  | negSucc x0 => exact p1 _ (sent x0)

theorem check : Tells id stable 19970 := by
  apply Tells.grow
  · let h2 := (Trace.source (fun s : Signal => s)).relay
    let h3 := Trace.input (fun s : Signal => s)
    let h5 := h3.pair (Trace.zero (extend (fun s : Signal => s)))
    let h8 := (Area.nat.trace (extend (fun s : Signal => s))).inside h3
    let h14 := (h8.ifThen (h2.inside ((Trace.digit 1 (extend (fun s : Signal => s))).pair h5))).forallWire
    let h15 := ((h8.ifThen (h2.inside ((Trace.digit 0 (extend (fun s : Signal => s))).pair h5))).forallWire).both h14
    exact h15
  decide
end Paint_Int

theorem Area.sim_Int : Area Int 20000 :=
  Area.closure Paint_Int.correct Paint_Int.covered Paint_Int.check

theorem Built.sim_Int_ofNat : Built Int.ofNat 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 0 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Built.sim_Int_negSucc : Built Int.negSucc 10000000 := by
  apply Built.grow
  · apply Routed.abs Area.nat
    exact (Trace.digit 1 _).pair ((Routed.var _ Nat).trace.pair (Trace.zero _))
  decide

theorem Area.int : Area Int 20000 := Area.sim_Int

def difference (a b : Nat) : Int := (a : Int) - b

theorem differenceAll (x : Int) : ∃ a b, x = difference a b := by
  exact ⟨x.toNat,(-x).toNat,by unfold difference;omega⟩
end
end Kinetic

/- KineticArithmeticZ -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem addOp (a b : Nat) : Nat.add a b = a + b := rfl

theorem mulOp (a b : Nat) : Nat.mul a b = a * b := rfl

theorem subOp (a b : Nat) : Nat.sub a b = a - b := rfl

theorem Built.difference : Built (@difference) (1000000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h7 := (h1.here).down h3
    let h10 := Built.sub.localize h3.plus
    let h13 := (Built.sim_Int_ofNat.localize h3.plus).call ((h10.call h7).call h4)
    let h19 := (h10.call ((h10.call h4).call h7)).call (Live.nat 1 h3.plus)
    let h20 := (Built.sim_Int_negSucc.localize h3.plus).call h19
    refine Live.close (Live.congr (h1.lam (h3.lam ((((Built.upto.localize h3.plus).call h4).call h7).ite h13 h20))) ?_)
    intro _
    funext a b
    change (if b ≤ a then ((a - b : Nat) : Int) else Int.negSucc (b - a - 1)) = (a : Int) - b
    split <;> omega
  decide

theorem Built.int_sub : Built ((fun x y : Int => x - y)) (100000000000) := by
  apply Built.grow
  · let h1 := Area.int.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h9 := Area.nat.localize h7.plus
    let h11 := Area.nat.localize h9.plus
    let h12 := h11.here
    let h17 := Built.difference.localize h11.plus
    let h20 := (((h5.here).down h7).down h9).down h11
    let h23 := ((h7.here).down h9).down h11
    let h26 := (h9.here).down h11
    let h28 := (h17.call h26).call h12
    let h30 := Built.add.localize h11.plus
    let h36 := (h17.call ((h30.call h20).call h12)).call ((h30.call h23).call h26)
    let h37 := (((((((h3.here).down h5).down h7).down h9).down h11).call ((h17.call h20).call h23)).call h28).is h36
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every (h9.every (h11.every h37))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      obtain ⟨a,b,rfl⟩ := differenceAll x
      obtain ⟨c,d,rfl⟩ := differenceAll y
      rw [h]
      simp only [Kinetic.difference,addOp]; omega
    rintro rfl a b c d
    simp only [Kinetic.difference,addOp]; omega
  decide

theorem Built.int_abs : Built (Int.natAbs) (100000000000) := by
  apply Built.grow
  · let h3 := (Area.int.localize (fun _ : Unit => digit 0)).arr (Area.nat.localize (fun _ : Unit => digit 0))
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h12 := (h5.here).down h7
    let h17 := Built.sub.localize h7.plus
    let h23 := ((Built.add.localize h7.plus).call ((h17.call h12).call h8)).call ((h17.call h8).call h12)
    let h24 := ((((h3.here).down h5).down h7).call (((Built.difference.localize h7.plus).call h12).call h8)).is h23
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every h24))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x
      obtain ⟨a,b,rfl⟩ := differenceAll x
      rw [h]
      simp only [Kinetic.difference,subOp,addOp]; omega
    rintro rfl a b
    simp only [Kinetic.difference,subOp,addOp]; omega
  decide
end
end Kinetic

/- KineticDivision -/
namespace Kinetic
open Classical
noncomputable section
universe v
set_option synthInstance.maxSize 500
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
attribute [local irreducible] Routed Trace Live Zone send graph pair digit port rep make field

theorem Built.div : Built ((fun a b : Nat => a / b)) (1000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := h1.arr (h1.arr h1)
    let h5 := Area.nat.localize h3.plus
    let h7 := Area.nat.localize h5.plus
    let h8 := h7.here
    let h9 := Live.nat 0 h7.plus
    let h13 := (h5.here).down h7
    let h15 := ((((h3.here).down h5).down h7).call h13).call h8
    let h18 := Built.less.localize h7.plus
    let h22 := Built.mul.localize h7.plus
    let h33 := (h22.call (((Built.add.localize h7.plus).call h15).call (Live.nat 1 h7.plus))).call h8
    let h35 := (((Built.upto.localize h7.plus).call ((h22.call h15).call h8)).call h13).and ((h18.call h13).call h33)
    refine Live.close (Live.solve (h3.lam (h5.every (h7.every (((h8.is h9).imp (h15.is h9)).and (((h18.call h9).call h8).imp h35))))) ?_)
    intro _ f
    dsimp only
    constructor
    · intro h
      funext x y
      by_cases w : y = 0
      · subst y;exact (Nat.div_zero x).trans ((h x 0).1 rfl).symm
      have v := (h x y).2 (Nat.pos_of_ne_zero w)
      exact Nat.div_eq_of_lt_le v.1 v.2
    rintro rfl x y
    refine ⟨fun q => by subst y;exact Nat.div_zero x,fun q => ⟨Nat.div_mul_le_self _ _,?_⟩⟩
    exact (Nat.div_lt_iff_lt_mul q).mp (Nat.lt_succ_self _)
  decide

theorem Built.dvd : Built ((fun a b : Nat => a ∣ b)) (100000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h5 := Area.nat.localize h3.plus
    let h12 := ((Built.mul.localize h5.plus).call (((h1.here).down h3).down h5)).call (h5.here)
    refine Live.close (Live.congr (h1.lam (h3.lam (h5.any (((h3.here).down h5).is h12)))) ?_)
    intro _;rfl
  decide

theorem Built.mod : Built ((fun a b : Nat => a % b)) (10000000) := by
  apply Built.grow
  · let h1 := Area.nat.localize (fun _ : Unit => digit 0)
    let h3 := Area.nat.localize h1.plus
    let h4 := h3.here
    let h6 := (h1.here).down h3
    let h13 := ((Built.mul.localize h3.plus).call h4).call (((Built.div.localize h3.plus).call h6).call h4)
    refine Live.close (Live.congr (h1.lam (h3.lam (((Built.sub.localize h3.plus).call h6).call h13))) ?_)
    intro _; funext a b;exact Nat.mod_eq_sub_mul_div.symm
  decide
end
end Kinetic
