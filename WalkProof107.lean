import Init

/- Record 107. The minimum exact deck for a family of return histories. -/

/- TaggedData.lean -/
/-! Two raw datatypes. The first stores tagged values and pairs.
The second is a labelled tree with four possible arities. No functions,
interpretation of nodes, reactions, algorithms or numbers are defined here.
The namespace keeps the original kernel names of the constructors. -/

namespace Fusion

inductive Dot where
  | blank
  | space (A : Type 8)
  | point {A : Type 8} (a : A)
  | pair (x y : Dot)

inductive Shape (A B C D : Type 8) where
  | atom (x : A)
  | pendant (y : B) (s : Shape A B C D)
  | bridge (z : C) (s t : Shape A B C D)
  | spray (w : D) (parts : Nat → Shape A B C D)

end Fusion

/- ReturnBase.lean -/
namespace ReturnLaw

abbrev Tape := List Bool
abbrev Ticket := List Tape

def words : Nat → List Tape
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def heads : Tape → Nat
  | [] => 0
  | b :: bs => b.toNat + heads bs

def home (w : Tape) (i : Nat) : Bool :=
  decide (heads (w.take (2 * i)) = i)

def report (n : Nat) (w : Tape) : Tape :=
  (List.range n).map fun i => home w (i+1)

def pool : List Nat → List Ticket
  | [] => [[]]
  | n :: ns =>
    (words (2*n)).flatMap fun w => (pool ns).map (report n w :: ·)

def hits {α : Type} (xs : List α) (q : α → Bool) : Nat :=
  (xs.filter q).length

def Exact {α : Type} (xs ys : List α) : Prop :=
  0 < ys.length ∧ ∀ q : α → Bool, hits xs q * ys.length = hits ys q * xs.length

def Feasible (ns : List Nat) (m : Nat) : Prop :=
  ∃ ys, Exact (pool ns) ys ∧ ys.length = m

noncomputable def price (ns : List Nat) : Nat := by
  classical
  exact ((List.range ((pool ns).length + 1)).find? fun m =>
    decide (Feasible ns m)).getD 0

end ReturnLaw

/- ClockFields.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

/-- A wire carries a value along with its type, or has no signal. -/
inductive Field.{i} where
  | dark
  | lit {A : Type i} (value : A)

abbrev Signal.{i} := List Field.{i} → Field.{i}
abbrev Gate.{i} := Signal.{i} → Signal.{i} → Signal.{i} → Signal.{i} → Signal.{i}

def light.{i,j} {X : Sort j} (x : X) : Field.{max i j} :=
  .lit (ULift.up.{i} (PLift.up x))

def detect.{i,j} (X : Sort j) (y : Field.{max i j})
    (on : X → Field.{max i j}) : Field.{max i j} :=
  if h : ∃ x : X, light.{i,j} x = y then on (choose h) else .dark

def fieldOf.{i,j,k} (X : Sort j) (Y : Signal.{max i j (k+1)})
    (s : List Field.{max i j (k+1)})
    (on : (X → Sort k) → Field.{max i j (k+1)}) : Field.{max i j (k+1)} :=
  if h : ∃ B : X → Sort k, ∀ a, light.{max i j (k+1),k+1} (B a) =
      Y (light.{max i j (k+1),j} a :: s) then on (choose h) else .dark

def window.{i,j,k} (x y : Signal.{max i (j+1) (k+1) ((imax j k)+1)})
    (s : List Field.{max i (j+1) (k+1) ((imax j k)+1)})
    (on : (X : Sort j) → (X → Sort k) → Field.{max i (j+1) (k+1) ((imax j k)+1)}) :=
  detect.{max i (j+1) (k+1) ((imax j k)+1),j+1} (Sort j) (x s) fun X =>
    fieldOf.{max i (j+1) (k+1) ((imax j k)+1),j,k} X y s (on X)

-- Domain and codomain levels select gates even when the field level is fixed.
set_option linter.checkUnivs false

def prodGate.{i,j,k} : Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y _ _ s => window.{i,j,k} x y s fun X Y =>
    light.{max i (j+1) (k+1) ((imax j k)+1),_} ((a : X) → Y a)

def fnGate.{i,j,k} : Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y b _ s => window.{i,j,k} x y s fun X Y =>
    if h : ∃ f : (a : X) → Y a, ∀ a, light.{max i (j+1) (k+1) ((imax j k)+1),k} (f a) =
        b (light.{max i (j+1) (k+1) ((imax j k)+1),j} a :: s)
    then light.{max i (j+1) (k+1) ((imax j k)+1),_} (choose h) else .dark

def feedGate.{i,j,k} : Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y f t s => window.{i,j,k} x y s fun X Y =>
    detect.{max i (j+1) (k+1) ((imax j k)+1),_} ((a : X) → Y a) (f s) fun g =>
    detect.{max i (j+1) (k+1) ((imax j k)+1),j} X (t s) fun a =>
    light.{max i (j+1) (k+1) ((imax j k)+1),k} (g a)

end
end ReturnLaw.Clock

/- ClockNetwork.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

def constant.{i,j} {A : Sort j} (a : A) : Signal.{max i j} := fun _ => light.{i,j} a

def tip.{i} : Signal.{i} := fun e => e.headD .dark
def advance.{i} : Gate.{i} := fun p _ _ _ e => p e.tail

structure Kit.{i} where
  seeds : List Signal.{i}
  gates : List Gate.{i}

/-- Every ordered choice of four inputs receives a distinct place. -/
def cross (gs : List Gate.{u}) (xs : List Signal.{u}) : List Signal.{u} :=
  gs.flatMap fun g => xs.flatMap fun a => xs.flatMap fun b =>
    xs.flatMap fun c => xs.map fun d => g a b c d

def network (K : Kit.{u}) : Nat → List Signal.{u}
  | 0 => tip :: K.seeds
  | k+1 => let xs := network K k
           xs ++ cross (advance :: K.gates) xs

def duration.{i} (f : Signal.{i+1}) : Nat :=
  if h : ∃ n : Nat, light.{i+1,1} n = f [] then choose h else 0

def lengths.{i} (K : Kit.{i+1}) (n : Nat) := (network K n).map duration

end
end ReturnLaw.Clock

/- ClockPalette.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

/-! The palette is closed across a rectangle of universe levels.
A sort gate, a function gate and an application gate are available
for every ordered choice of a domain and a fibre. -/

set_option linter.checkUnivs false

def trio.{i,j} : List Gate.{max 16 (i+1) (j+1) ((imax i j)+1)} :=
  [prodGate.{16,i,j},fnGate.{16,i,j},feedGate.{16,i,j}]

def row.{i} : List (List Gate.{max 16 (i+1)}) :=
  [trio.{i,0},
   trio.{i,1},
   trio.{i,2},
   trio.{i,3},
   trio.{i,4},
   trio.{i,5},
   trio.{i,6},
   trio.{i,7},
   trio.{i,8},
   trio.{i,9},
   trio.{i,10},
   trio.{i,11},
   trio.{i,12},
   trio.{i,13},
   trio.{i,14},
   trio.{i,15}]

def grid : List (List (List Gate.{16})) :=
  [row.{0},row.{1},row.{2},row.{3},row.{4},row.{5},row.{6},row.{7},row.{8},row.{9},row.{10},row.{11},row.{12},row.{13},row.{14},row.{15}]

def basics : List Signal.{16} :=
  [constant.{16,_} (Sort 0),
   constant.{16,_} (Sort 1),
   constant.{16,_} (Sort 2),
   constant.{16,_} (Sort 3),
   constant.{16,_} (Sort 4),
   constant.{16,_} (Sort 5),
   constant.{16,_} (Sort 6),
   constant.{16,_} (Sort 7),
   constant.{16,_} (Sort 8),
   constant.{16,_} (Sort 9),
   constant.{16,_} (Sort 10),
   constant.{16,_} (Sort 11),
   constant.{16,_} (Sort 12),
   constant.{16,_} (Sort 13),
   constant.{16,_} (Sort 14),
   constant.{16,_} (Nat),
   constant.{16,_} (Bool),
   constant.{16,_} (Int),
   constant.{16,_} (Unit),
   constant.{16,_} (Empty),
   constant.{16,_} (True),
   constant.{16,_} (False),
   constant.{16,_} (true),
   constant.{16,_} (false),
   constant.{16,_} (()),
   constant.{16,_} (0),
   constant.{16,_} (1),
   constant.{16,_} (2),
   constant.{16,_} (Nat.succ),
   constant.{16,_} (Nat.pred),
   constant.{16,_} (Nat.add),
   constant.{16,_} (Nat.mul),
   constant.{16,_} (Nat.sub),
   constant.{16,_} (Nat.div),
   constant.{16,_} (Nat.mod),
   constant.{16,_} (Nat.pow),
   constant.{16,_} (Nat.le),
   constant.{16,_} (Nat.lt),
   constant.{16,_} ((max : Nat → Nat → Nat)),
   constant.{16,_} ((min : Nat → Nat → Nat)),
   constant.{16,_} (List.range),
   constant.{16,_} ((fun l : List Nat => l.sum)),
   constant.{16,_} (And),
   constant.{16,_} (Or),
   constant.{16,_} (Not),
   constant.{16,_} (Iff),
   constant.{16,_} (Decidable),
   constant.{16,_} (Classical.propDecidable),
   constant.{16,_} (@Decidable.decide),
   constant.{16,_} (Fusion.Dot),
   constant.{16,_} (Fusion.Dot.blank),
   constant.{16,_} (Fusion.Dot.space),
   constant.{16,_} (@Fusion.Dot.point),
   constant.{16,_} (Fusion.Dot.pair),
   constant.{16,_} (@Fusion.Shape),
   constant.{16,_} (@Fusion.Shape.atom),
   constant.{16,_} (@Fusion.Shape.pendant),
   constant.{16,_} (@Fusion.Shape.bridge),
   constant.{16,_} (@Fusion.Shape.spray)]

end
end ReturnLaw.Clock

/- ClockBasis.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

set_option linter.checkUnivs false

def unaryBasis.{i} : List Signal.{max 16 (i+3)} :=
  [constant.{max 16 (i+3),_} (@List.{i}),
   constant.{max 16 (i+3),_} (@List.nil.{i}),
   constant.{max 16 (i+3),_} (@List.cons.{i}),
   constant.{max 16 (i+3),_} (@List.append.{i}),
   constant.{max 16 (i+3),_} (@List.length.{i}),
   constant.{max 16 (i+3),_} (@List.headD.{i}),
   constant.{max 16 (i+3),_} (@List.tail.{i}),
   constant.{max 16 (i+3),_} (@List.flatten.{i}),
   constant.{max 16 (i+3),_} (@List.reverse.{i}),
   constant.{max 16 (i+3),_} (@List.replicate.{i}),
   constant.{max 16 (i+3),_} (@List.drop.{i}),
   constant.{max 16 (i+3),_} (@List.take.{i}),
   constant.{max 16 (i+3),_} (@List.filter.{i}),
   constant.{max 16 (i+3),_} (@List.getD.{i}),
   constant.{max 16 (i+3),_} (@Option.{i}),
   constant.{max 16 (i+3),_} (@Option.none.{i}),
   constant.{max 16 (i+3),_} (@Option.some.{i}),
   constant.{max 16 (i+3),_} (@Option.getD.{i}),
   constant.{max 16 (i+3),_} (@List.Mem.{i}),
   constant.{max 16 (i+3),_} (@Eq.{i+1}),
   constant.{max 16 (i+3),_} (@Eq.refl.{i+1}),
   constant.{max 16 (i+3),_} (@Exists.{i+1}),
   constant.{max 16 (i+3),_} (@Classical.choose.{i+1}),
   constant.{max 16 (i+3),_} (@ite.{i+1}),
   constant.{max 16 (i+3),_} (@dite.{i+1}),
   constant.{max 16 (i+3),_} (@cast.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.mk.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.val.{i+1}),
   constant.{max 16 (i+3),_} (@Nat.rec.{i+1}),
   constant.{max 16 (i+3),_} (@Nat.strongRecOn.{i+1}),
   constant.{max 16 (i+3),_} (@Fusion.Dot.casesOn.{i+1}),
   constant.{max 16 (i+3),_} (fun (A : Type i) (l : List A) (j : Nat) (a : A) => (l[j]?).getD a),
   constant.{max 16 (i+3),_} (fun (A : Type i) (a : A) (l : List A) => a ∈ l)]

def logic : List Signal.{16} :=
  [constant.{16,_} (@Eq.{0}),
   constant.{16,_} (@Eq.refl.{0}),
   constant.{16,_} (@Exists.{0}),
   constant.{16,_} (@Classical.choose.{0}),
   constant.{16,_} (@ite.{0}),
   constant.{16,_} (@dite.{0}),
   constant.{16,_} (@cast.{0}),
   constant.{16,_} (@Subtype.{0}),
   constant.{16,_} (@Subtype.mk.{0}),
   constant.{16,_} (@Subtype.val.{0}),
   constant.{16,_} (@Nat.rec.{0}),
   constant.{16,_} (@Nat.strongRecOn.{0}),
   constant.{16,_} (@Fusion.Dot.casesOn.{0})]

def binaryBasis.{i,j} : List Signal.{max 16 (i+2) (j+2)} :=
  [constant.{max 16 (i+2) (j+2),_} (@ULift.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@ULift.up.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@ULift.down.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.mk.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.fst.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.snd.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.inl.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.inr.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.mk.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.fst.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.snd.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.map.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.flatMap.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.foldl.{i,j})]

def singles : List (List Signal.{16}) :=
  [logic,unaryBasis.{0},
   unaryBasis.{1},
   unaryBasis.{2},
   unaryBasis.{3},
   unaryBasis.{4},
   unaryBasis.{5},
   unaryBasis.{6},
   unaryBasis.{7},
   unaryBasis.{8},
   unaryBasis.{9},
   unaryBasis.{10},
   unaryBasis.{11},
   unaryBasis.{12},
   unaryBasis.{13}]

def group.{i} : List (List Signal.{max 16 (i+2)}) :=
  [binaryBasis.{i,0},
   binaryBasis.{i,1},
   binaryBasis.{i,2},
   binaryBasis.{i,3},
   binaryBasis.{i,4},
   binaryBasis.{i,5},
   binaryBasis.{i,6},
   binaryBasis.{i,7},
   binaryBasis.{i,8},
   binaryBasis.{i,9},
   binaryBasis.{i,10},
   binaryBasis.{i,11},
   binaryBasis.{i,12},
   binaryBasis.{i,13}]

def doubles : List (List (List Signal.{16})) :=
  [group.{0},group.{1},group.{2},group.{3},group.{4},group.{5},group.{6},group.{7},group.{8},group.{9},group.{10},group.{11},group.{12},group.{13}]

def palette : Kit.{16} :=
  ⟨basics ++ singles.flatten ++ doubles.flatten.flatten, grid.flatten.flatten⟩

end
end ReturnLaw.Clock

/- ColorReturnLaw.lean -/
namespace ReturnLaw
noncomputable section

/-- Give each network output its own walk, even when two lengths agree. -/
def survey (height : Nat) : Nat :=
  price (Clock.lengths Clock.palette height)

/-- A depth for each unsigned 64-bit word. -/
def first := survey (2^64)

end
end ReturnLaw

namespace TreeColors

/-- Give the second network one level per ticket of a minimum first sample. -/
noncomputable def hundredSeventhEntry : Nat := ReturnLaw.survey ReturnLaw.first

end TreeColors

#check TreeColors.hundredSeventhEntry
#print axioms TreeColors.hundredSeventhEntry

/- Exact deck size and return histories. -/

/- ReturnCounts.lean -/
namespace ReturnLaw

variable {α β : Type}

theorem hitsCongr {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : hits xs p = hits xs q :=
  congrArg List.length (List.filter_congr h)

theorem hitsOfIff {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = true ↔ q x = true) : hits xs p = hits xs q :=
  hitsCongr fun x hx => Bool.eq_iff_iff.mpr (h x hx)

theorem hitsAll {xs : List α} {q : α → Bool} (h : ∀ x ∈ xs, q x = true) :
    hits xs q = xs.length :=
  congrArg List.length (List.filter_eq_self.mpr h)

theorem hitsNone {xs : List α} {q : α → Bool} (h : ∀ x ∈ xs, ¬q x = true) :
    hits xs q = 0 := by
  rw [hits, List.filter_eq_nil_iff.mpr h]; rfl

theorem hitsMap (xs : List β) (f : β → α) (p : α → Bool) :
    hits (xs.map f) p = hits xs (p ∘ f) := by
  simp only [hits, List.filter_map, List.length_map]

theorem hitsAppend (xs ys : List α) (p : α → Bool) :
    hits (xs ++ ys) p = hits xs p + hits ys p := by
  simp only [hits, List.filter_append, List.length_append]

theorem hitsSplit (xs : List α) (p q : α → Bool) :
    hits xs (fun x => p x && q x) + hits xs (fun x => p x && !q x) = hits xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold hits at *
    cases hx : p x <;> cases hy : q x <;>
      simp only [List.filter_cons, hx, hy, Bool.not_false, Bool.not_true,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem grid (xs : List α) (f : α → List β) (q : β → Bool)
    (p : α → Bool) (m : Nat)
    (h : ∀ x ∈ xs, hits (f x) q = if p x then m else 0) :
    hits (xs.flatMap f) q = hits xs p * m := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    rw [List.flatMap_cons, hitsAppend, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    cases hx : p x <;> simp [hits, hx, Nat.succ_mul, Nat.add_comm]

theorem gridLength (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ xs, (f x).length = m) : (xs.flatMap f).length = xs.length * m := by
  have allEq (ys : List β) : hits ys (fun _ => true) = ys.length := hitsAll fun _ _ => rfl
  have allXs : hits xs (fun _ => true) = xs.length := hitsAll fun _ _ => rfl
  simpa only [allEq, allXs] using grid xs f (fun _ => true) (fun _ => true) m
    (fun x hx => (allEq (f x)).trans (h x hx))

theorem wordsLength (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem tapeLength {n : Nat} {w : Tape} (hw : w ∈ words n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> simp [ih hv]

theorem block (m n : Nat) (P p q : Tape → Bool)
    (h : ∀ x y : Tape, x.length = m → y.length = n → P (x ++ y) = (p x && q y)) :
    hits (words (m+n)) P = hits (words m) p * hits (words n) q := by
  induction m generalizing P p with
  | zero =>
    rw [Nat.zero_add, hitsCongr (p := P) (q := fun y => p [] && q y)
      (fun y hy => h [] y rfl (tapeLength hy))]
    cases hx : p [] with
    | false =>
      rw [hitsNone (by simp), hitsNone (xs := words 0) (q := p) (by simp [words, hx]), Nat.zero_mul]
    | true =>
      rw [hitsAll (xs := words 0) (q := p) (by simp [words, hx]), wordsLength, Nat.pow_zero, Nat.one_mul]
      exact hitsCongr fun _ _ => rfl
  | succ m ih =>
    rw [Nat.succ_add, words, words, hitsAppend, hitsAppend,
      hitsMap, hitsMap, hitsMap, hitsMap, Nat.add_mul]
    congr 1
    · exact ih _ _ (fun x y hx hy => h (false :: x) y (by simp [hx]) hy)
    · exact ih _ _ (fun x y hx hy => h (true :: x) y (by simp [hx]) hy)

end ReturnLaw

/- ReturnCenter.lean -/
namespace ReturnLaw

def bin (n k : Nat) : Nat := hits (words n) fun w => decide (heads w = k)
def central (n : Nat) : Nat := bin (2*n) n

theorem pascal (n k : Nat) : bin (n+1) (k+1) = bin n (k+1) + bin n k := by
  unfold bin
  rw [words, hitsAppend, hitsMap, hitsMap]
  congr 1
  · exact hitsCongr fun x _ => by simp [heads]
  · exact hitsCongr fun x _ => by simp [heads, Nat.add_comm 1]

theorem leftCol (n : Nat) : bin n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold bin at *
    rw [words, hitsAppend, hitsMap, hitsMap, hitsNone (q := _ ∘ (true :: ·)) (by simp [heads]),
      Nat.add_zero]
    exact (hitsCongr (fun x _ => by simp [heads])).trans ih

theorem topRow (k : Nat) : bin 0 (k+1) = 0 := by
  simp [bin, hits, words, heads]

theorem pointed (n k : Nat) : (k+1) * bin (n+1) (k+1) = (n+1) * bin n k := by
  induction n generalizing k with
  | zero =>
    rw [pascal, topRow]
    cases k with
    | zero => rfl
    | succ k => rw [topRow, Nat.add_zero, Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    rw [pascal, Nat.mul_add, ih, Nat.succ_mul k, Nat.succ_mul (n+1), ← Nat.add_assoc]
    cases k with
    | zero => simp [leftCol]
    | succ k => rw [ih k, ← Nat.mul_add, ← pascal]

theorem offCenter (n : Nat) : (n+1) * bin (2*n+1) n = (2*n+1) * central n := by
  have h : n * bin (2*n+1) n + (2*n+1) * central n =
      (2*n+1) * bin (2*n+1) n := by
    cases n with
    | zero => rfl
    | succ n => rw [pointed, central, ← Nat.mul_add, Nat.add_comm (bin _ n), ← pascal]
  apply Nat.add_left_cancel (n := n * bin (2*n+1) n)
  rw [h, ← Nat.add_mul, show 2*n+1 = n + (n+1) by omega]

theorem centralStep (n : Nat) :
    (n+1) * central (n+1) = 2 * ((2*n+1) * central n) := by
  change (n+1) * bin (2*(n+1)) (n+1) = _
  rw [show 2*(n+1) = 2*n+1+1 by omega, pointed,
    show 2*n+1+1 = 2*(n+1) by omega, Nat.mul_assoc 2, offCenter]

end ReturnLaw

/- ReturnDigits.lean -/
namespace ReturnLaw

def ones (n : Nat) : Nat :=
  if n = 0 then 0 else ones (n/2) + n%2
termination_by n
decreasing_by omega

theorem onesZero : ones 0 = 0 := by rw [ones]; rfl

theorem onesEven (n : Nat) : ones (2*n) = ones n := by
  by_cases h : n = 0
  · rw [h, Nat.mul_zero]
  · rw [ones, ite_eq_right (by omega), show 2*n/2 = n by omega, show 2*n%2 = 0 by omega, Nat.add_zero]

theorem onesOdd (n : Nat) : ones (2*n+1) = ones n + 1 := by
  rw [ones, ite_eq_right (by omega), show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]

theorem digitLimit (n : Nat) : ones n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ones]
    split
    · omega
    · have := ih (n/2) (by omega); omega

theorem carry (n : Nat) :
    ∃ k a, n+1 = 2^k * (2*a+1) ∧ ones n + 1 = ones (n+1) + k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 2*(n/2)
    · let t := n/2
      have ht : n = 2*t := h
      exact ⟨0, t, by rw [ht, Nat.pow_zero, Nat.one_mul], by rw [ht, onesEven, onesOdd]⟩
    · let t := n/2
      obtain ⟨k,a,ha,hk⟩ := ih t (by unfold t; omega)
      have ht : n = 2*t+1 := by unfold t; omega
      refine ⟨k+1, a, ?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← ha]; omega
      · rw [ht, onesOdd, show 2*t+1+1 = 2*(t+1) by omega, onesEven]; omega

theorem stepLimit (n : Nat) : ones (n+1) ≤ ones n + 1 := by
  obtain ⟨_,_,_,h⟩ := carry n
  omega

theorem subadd (m n : Nat) : ones (m+n) ≤ ones m + ones n := by
  by_cases h : m+n = 0
  · rw [h, onesZero]; omega
  let a := m/2
  let b := n/2
  have ih := subadd a b
  have ma : m = 2*a ∨ m = 2*a+1 := by unfold a; omega
  have nb : n = 2*b ∨ n = 2*b+1 := by unfold b; omega
  rcases ma with ha|ha <;> rcases nb with hb|hb <;> rw [ha, hb]
  · rw [← Nat.mul_add, onesEven, onesEven, onesEven]; exact ih
  · rw [show 2*a+(2*b+1) = 2*(a+b)+1 by omega, onesOdd, onesEven, onesOdd]; omega
  · rw [show 2*a+1+2*b = 2*(a+b)+1 by omega, onesOdd, onesOdd, onesEven]; omega
  · rw [show 2*a+1+(2*b+1) = 2*(a+b+1) by omega, onesEven, onesOdd, onesOdd]
    have := stepLimit (a+b)
    omega
termination_by m+n
decreasing_by omega

end ReturnLaw

/- ReturnKummer.lean -/
namespace ReturnLaw

def Sharp (e x : Nat) : Prop := ∃ a : Nat, x = 2^e * (2*a+1)

theorem Sharp.dvd {e x : Nat} (h : Sharp e x) : 2^e ∣ x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨_, ha⟩

theorem Sharp.mul {e f x y : Nat} (hx : Sharp e x) (hy : Sharp f y) :
    Sharp (e+f) (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨a*(2*b+1)+b, ?_⟩
  rw [Nat.pow_add, Nat.mul_mul_mul_comm (2^e), Nat.add_mul (2*a),
    Nat.one_mul, Nat.mul_assoc 2 a]
  congr 1
  omega

theorem stripOdds (k a x : Nat) (h : 2^k ∣ (2*a+1)*x) : 2^k ∣ x := by
  induction k generalizing x with
  | zero => exact Nat.one_dvd x
  | succ k ih =>
    have he : 2 ∣ (2*a+1)*x := Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : 1 ≤ k+1)) h
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at he
    have : 2 ∣ x := by omega
    obtain ⟨t,rfl⟩ := this
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_left_comm] at h
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_dvd_mul_left 2 (ih t (Nat.dvd_of_mul_dvd_mul_left (by decide) h))

theorem Sharp.pull {e f x y : Nat} (h : Sharp (e+f) (x*y)) (hx : Sharp e x) : Sharp f y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,hb⟩ := h
  rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc] at hb
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hb
  obtain ⟨t,rfl⟩ := stripOdds f a y ⟨_,eq⟩
  rw [Nat.mul_left_comm] at eq
  have ho := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at ho
  exact ⟨t/2, by rw [show 2*(t/2)+1 = t by omega]⟩

theorem exactCenter (n : Nat) : Sharp (ones n) (central n) := by
  induction n with
  | zero => rw [onesZero]; exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,a,ha,hk⟩ := carry n
    refine Sharp.pull (e := k) (x := n+1) ?_ ⟨a,ha⟩
    rw [centralStep, Nat.add_comm k, ← hk, Nat.add_comm (ones n)]
    have h : Sharp 1 2 := ⟨0,rfl⟩
    have o : Sharp 0 (2*n+1) := ⟨n,by simp⟩
    exact h.mul (by simpa using o.mul ih)

end ReturnLaw

/- ReturnSegments.lean -/
namespace ReturnLaw

theorem leastIndex {p : Nat → Prop} {i : Nat} (hi : p i) :
    ∃ j, p j ∧ ∀ k, p k → j ≤ k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ p j
    · obtain ⟨j,hj,hp⟩ := h
      exact ih j hj hp
    · exact ⟨i,hi,fun k hk => Nat.le_of_not_gt fun lt => h ⟨k,lt,hk⟩⟩

theorem headsAppend (x y : Tape) : heads (x++y) = heads x + heads y := by
  induction x with
  | nil => simp [heads]
  | cons b x ih => simp [heads, ih, Nat.add_assoc]

theorem atSplit {x y : Tape} {m : Nat} (hx : x.length = 2*m) :
    home (x++y) m = true ↔ heads x = m := by
  simp [home, hx]

theorem reset {x y : Tape} {m : Nat} (hx : x.length = 2*m) (h : heads x = m)
    (j : Nat) : home (x++y) (m+j) = home y j := by
  unfold home
  rw [Nat.mul_add, List.take_append, List.take_of_length_le (by omega), hx, headsAppend, h]
  simp

def Vis (n : Nat) (R : Nat → Prop) (w : Tape) : Prop :=
  ∀ j, j < n → R j → home w (j+1) = true

theorem segment {n i : Nat} {R : Nat → Prop} (hi : i < n) (hr : R i)
    (hmin : ∀ k, k < n ∧ R k → i ≤ k)
    {x y : Tape} (hx : x.length = 2*(i+1)) :
    Vis n R (x++y) ↔ heads x = i+1 ∧ Vis (n-(i+1)) (fun j => R (i+1+j)) y := by
  constructor
  · intro h
    have e := (atSplit (y := y) hx).mp (h i hi hr)
    refine ⟨e, fun j hj hR => ?_⟩
    rw [← reset hx e, ← Nat.add_assoc]
    exact h _ (by omega) hR
  · rintro ⟨e,b⟩ j hj hR
    have hig := hmin j ⟨hj,hR⟩
    by_cases he : j = i
    · rw [he]; exact (atSplit hx).mpr e
    · have hj' : j = i+1+(j-(i+1)) := by omega
      rw [hj'] at hR ⊢
      rw [Nat.add_assoc, reset hx e]
      exact b _ (by omega) hR

theorem factor (n : Nat) (R : Nat → Prop) [DecidablePred (Vis n R)] :
    2^ones n ∣ hits (words (2*n)) (fun w => decide (Vis n R w)) := by
  classical
  induction n using Nat.strongRecOn generalizing R with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ R j
    · obtain ⟨j,hj⟩ := h
      obtain ⟨i,⟨hi,hr⟩,hm⟩ := leastIndex (p := fun k => k < n ∧ R k) (i := j) hj
      let m := i+1
      let l := n-m
      let S := fun j => R (m+j)
      have nn : n = m+l := by unfold l m; omega
      have e : hits (words (2*n)) (fun w => decide (Vis n R w)) =
          central m * hits (words (2*l)) (fun w => decide (Vis l S w)) := by
        rw [show 2*n = 2*m + 2*l by omega]
        apply block
        intro x y hx _
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        exact segment hi hr hm hx
      rw [e]
      have e' : ones n ≤ ones m + ones l := nn.symm ▸ subadd m l
      apply Nat.dvd_trans (Nat.pow_dvd_pow _ e')
      rw [Nat.pow_add]
      exact Nat.mul_dvd_mul (exactCenter m).dvd (ih l (by unfold m at nn; omega) S)
    · rw [hitsAll (by
        intro x _
        exact decide_eq_true fun k hk hr => False.elim (h ⟨k,hk,hr⟩)), wordsLength]
      exact Nat.pow_dvd_pow _ (by have := digitLimit n; omega)

end ReturnLaw

/- ReturnPatterns.lean -/
namespace ReturnLaw

def miss (b : List Nat) (w : Tape) : Bool :=
  b.all fun i => !home w (i+1)

theorem signedFactor (n : Nat) (R : Nat → Prop) [DecidablePred (Vis n R)]
    (b : List Nat) (hb : ∀ i ∈ b, i < n) :
    2^ones n ∣ hits (words (2*n)) (fun w => decide (Vis n R w) && miss b w) := by
  classical
  induction b generalizing R with
  | nil => simpa [miss] using factor n R
  | cons i b ih =>
    have hi := hb i (by simp)
    have h := fun j (hj : j ∈ b) => hb j (by simp [hj])
    let p := fun w => decide (Vis n R w) && miss b w
    let q := fun w => home w (i+1)
    let S := fun j => R j ∨ i = j
    have pos : hits (words (2*n)) (fun w => p w && q w) =
        hits (words (2*n)) (fun w => decide (Vis n S w) && miss b w) := by
      apply hitsOfIff
      intro w _
      simp only [p, q, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨v,m⟩,hi'⟩
        refine ⟨?_,m⟩
        rintro j hj (r|rfl)
        · exact v _ hj r
        · exact hi'
      · rintro ⟨v,m⟩
        exact ⟨⟨fun j hj r => v j hj (.inl r),m⟩, v i hi (.inr rfl)⟩
    have neg : hits (words (2*n)) (fun w => p w && !q w) =
        hits (words (2*n)) (fun w => decide (Vis n R w) && miss (i :: b) w) := by
      apply hitsCongr
      intro w _
      simp only [p, q, miss, List.all_cons, Bool.and_assoc]
      rw [Bool.and_comm _ (!home w (i+1))]
    rw [← neg]
    apply (Nat.dvd_add_iff_right (pos.symm ▸ ih S h :
      2^ones n ∣ hits (words (2*n)) (fun w => p w && q w))).mpr
    rw [hitsSplit]
    exact ih R h

theorem reportLength (n : Nat) (w : Tape) : (report n w).length = n := by
  simp [report]

theorem getReport {n : Nat} {w : Tape} {i : Nat} (hi : i < n) :
    (report n w)[i]? = some (home w (i+1)) := by
  simp [report, hi]

theorem multiplicity (n : Nat) (t : Tape) :
    2^ones n ∣ hits (words (2*n)) (fun w => decide (report n w = t)) := by
  classical
  by_cases ht : t.length = n
  · let R := fun (i : Nat) => t[i]? = some true
    let b := (List.range n).filter (fun i => decide (t[i]? = some false))
    have hb : ∀ i, i ∈ b ↔ i < n ∧ t[i]? = some false := by simp [b]
    have eq : hits (words (2*n)) (fun w => decide (report n w = t)) =
        hits (words (2*n)) (fun w => decide (Vis n R w) && miss b w) := by
      apply hitsOfIff
      intro w _
      simp only [Bool.and_eq_true, decide_eq_true_eq, miss, List.all_eq_true, Bool.not_eq_true']
      constructor
      · intro he
        constructor
        · intro j hj r
          unfold R at r
          rw [← he, getReport hj] at r
          exact Option.some.inj r
        · intro j hj
          obtain ⟨hj',hf⟩ := (hb j).mp hj
          rw [← he, getReport hj'] at hf
          exact Option.some.inj hf
      · rintro ⟨pos,neg⟩
        apply List.ext_getElem (by rw [reportLength, ht])
        intro i hi hit
        have hn : i < n := by omega
        have e := getReport (w := w) hn
        rw [List.getElem?_eq_getElem hi] at e
        rw [Option.some.inj e]
        cases ha : t[i] with
        | false => exact neg i ((hb i).mpr ⟨hn, by rw [List.getElem?_eq_getElem hit, ha]⟩)
        | true => exact pos i hn (by unfold R; rw [List.getElem?_eq_getElem hit, ha])
    rw [eq]
    exact signedFactor n R b fun i hi => ((hb i).mp hi).1
  · rw [hitsNone]
    · exact Nat.dvd_zero _
    · intro w _ h
      rw [← of_decide_eq_true h, reportLength] at ht
      contradiction

end ReturnLaw

/- ReturnJoint.lean -/
namespace ReturnLaw

def tosses (ns : List Nat) : Nat := (ns.map fun n => 2*n).sum
def savings (ns : List Nat) : Nat := (ns.map ones).sum
def cost (ns : List Nat) : Nat := (ns.map fun n => 2*n - ones n).sum

theorem account (ns : List Nat) : tosses ns = savings ns + cost ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change 2*n + tosses ns = ones n + savings ns + (2*n - ones n + cost ns)
    have := digitLimit n
    omega

theorem fullSize (ns : List Nat) : (pool ns).length = 2^tosses ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [pool, gridLength _ _ (pool ns).length (by simp), wordsLength, ih, ← Nat.pow_add]
    rfl

theorem divisible (ns : List Nat) (t : Ticket) :
    2^savings ns ∣ hits (pool ns) (fun x => decide (x = t)) := by
  induction ns generalizing t with
  | nil => exact Nat.one_dvd _
  | cons n ns ih =>
    cases t with
    | nil =>
      rw [hitsNone]
      · exact Nat.dvd_zero _
      · intro x hx e; rw [of_decide_eq_true e] at hx; simp [pool] at hx
    | cons r t =>
      let q := fun x => decide (x = r :: t)
      let p := fun w => decide (report n w = r)
      let m := hits (pool ns) (fun x => decide (x = t))
      have h : ∀ w ∈ words (2*n), hits ((pool ns).map (report n w :: ·)) q =
          if p w then m else 0 := by
        intro w _
        rw [hitsMap]
        by_cases e : report n w = r
        · simp [p, e, q, m, Function.comp_def]
        · rw [ite_eq_right (by simp [p, e])]
          exact hitsNone (by simp [q, e])
      change 2^(ones n + savings ns) ∣ hits _ q
      rw [pool, grid _ _ q p m h, Nat.pow_add]
      exact Nat.mul_dvd_mul (multiplicity n r) (ih t)

def lastHome (w : Tape) : Bool := w.getLast?.getD true
def allHome (t : Ticket) : Bool := t.all lastHome

theorem lastReturn (n : Nat) (w : Tape) (hw : w.length = 2*n) :
    lastHome (report n w) = decide (heads w = n) := by
  cases n with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero hw
    rw [this]; rfl
  | succ n =>
    simp [lastHome, report, List.range_succ, home, List.take_of_length_le (Nat.le_of_eq hw)]

theorem finalStep (n : Nat) (ns : List Nat) :
    hits (pool (n::ns)) allHome = central n * hits (pool ns) allHome := by
  let p := fun w => decide (heads w = n)
  have h : ∀ w ∈ words (2*n), hits ((pool ns).map (report n w :: ·)) allHome =
      if p w then hits (pool ns) allHome else 0 := by
    intro w hw
    rw [hitsMap]
    have e := lastReturn n w (tapeLength hw)
    cases b : p w with
    | false =>
      exact hitsNone (by simp [allHome, e, show decide (heads w = n) = false from b])
    | true =>
      exact hitsCongr fun t _ => by simp only [Function.comp_apply, allHome,
        List.all_cons, e, show decide (heads w = n) = true from b, Bool.true_and]
  rw [pool, grid _ _ _ p _ h]
  rfl

theorem finalSharp (ns : List Nat) : Sharp (savings ns) (hits (pool ns) allHome) := by
  induction ns with
  | nil => exact ⟨0,rfl⟩
  | cons n ns ih =>
    rw [finalStep]
    exact (exactCenter n).mul ih

end ReturnLaw

/- ReturnCompress.lean -/
namespace ReturnLaw

variable {α : Type} [DecidableEq α]

def shrink (d : Nat) : Nat → List α → List α
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, x :: xs =>
    let m := hits (x :: xs) fun a => decide (a = x)
    List.replicate (m/d) x ++ shrink d fuel (xs.filter fun a => decide (a ≠ x))

theorem filterOne (xs : List α) (q : α → Bool) (x : α) :
    hits xs q = (if q x then hits xs (fun a => decide (a = x)) else 0) +
      hits (xs.filter fun a => decide (a ≠ x)) q := by
  rw [← hitsSplit xs q (fun a => decide (a = x))]
  congr 1
  · cases e : q x with
    | true =>
      apply hitsCongr
      intro y _
      by_cases h : y = x <;> simp [h, e]
    | false =>
      apply hitsNone
      intro y _
      by_cases h : y = x <;> simp [h, e]
  · simp [hits, List.filter_filter]

theorem filterDiv {d : Nat} {xs : List α}
    (h : ∀ a, d ∣ hits xs (fun b => decide (b = a))) (x a : α) :
    d ∣ hits (xs.filter fun b => decide (b ≠ x)) (fun b => decide (b = a)) := by
  by_cases e : a = x
  · rw [hitsNone]
    · exact Nat.dvd_zero _
    · simp [e]
  · have ha := h a
    rwa [filterOne _ _ x, ite_eq_right (by simp [Ne.symm e]), Nat.zero_add] at ha

omit [DecidableEq α] in
theorem hitsReplicate (n : Nat) (x : α) (q : α → Bool) :
    hits (List.replicate n x) q = if q x then n else 0 := by
  cases h : q x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  case true =>
    rw [hitsAll, List.length_replicate]
    simp only [List.mem_replicate]
    rintro _ ⟨_,rfl⟩
    exact h
  case false =>
    apply hitsNone
    simp only [List.mem_replicate]
    rintro _ ⟨_,rfl⟩
    simp [h]

theorem shrinkCount {d fuel : Nat} {xs : List α} (hle : xs.length ≤ fuel)
    (h : ∀ a, d ∣ hits xs (fun b => decide (b = a))) (q : α → Bool) :
    hits xs q = d * hits (shrink d fuel xs) q := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, shrink, hits]
  | succ k ih =>
    cases xs with
    | nil => simp [shrink, hits]
    | cons x xs =>
      have rest : (x :: xs).filter (fun b => decide (b ≠ x)) =
          xs.filter (fun b => decide (b ≠ x)) := by simp
      have hd := filterDiv h x
      rw [rest] at hd
      have ht := ih (Nat.le_trans (List.length_filter_le _ xs) (Nat.le_of_succ_le_succ hle)) hd
      rw [filterOne _ q x, rest, ht, shrink, hitsAppend, hitsReplicate, Nat.mul_add]
      cases e : q x <;> simp [Nat.mul_div_cancel' (h x)]

end ReturnLaw

/- ReturnExact.lean -/
namespace ReturnLaw

def sample (ns : List Nat) : List Ticket :=
  shrink (2^savings ns) (pool ns).length (pool ns)

theorem scaled (ns : List Nat) (q : Ticket → Bool) :
    hits (pool ns) q = 2^savings ns * hits (sample ns) q :=
  shrinkCount (Nat.le_refl _) (divisible ns) q

theorem sampleSize (ns : List Nat) : (sample ns).length = 2^cost ns := by
  have hs := scaled ns (fun _ => true)
  rw [hitsAll (by intros; rfl), hitsAll (by intros; rfl), fullSize,
    account, Nat.pow_add] at hs
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hs.symm

theorem represents (ns : List Nat) : Exact (pool ns) (sample ns) := by
  refine ⟨by rw [sampleSize]; exact Nat.pow_pos (by decide), fun q => ?_⟩
  rw [sampleSize, scaled, fullSize, account, Nat.pow_add]
  ac_rfl

def Terminal (ns : List Nat) (m : Nat) : Prop :=
  0 < m ∧ ∃ h : Nat, h ≤ m ∧ hits (pool ns) allHome * m = h * (pool ns).length

theorem forget {ns : List Nat} {m : Nat} (h : Feasible ns m) : Terminal ns m := by
  obtain ⟨ys,⟨hp,hq⟩,rfl⟩ := h
  exact ⟨hp, hits ys allHome, List.length_filter_le _ _, hq allHome⟩

theorem obstruct {ns : List Nat} {m : Nat} (h : Terminal ns m) :
    0 < m ∧ 2^cost ns ∣ m := by
  obtain ⟨hp,r,_,eq⟩ := h
  obtain ⟨a,ha⟩ := finalSharp ns
  rw [ha, fullSize, account, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm r] at eq
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  rw [Nat.mul_comm r] at e
  exact ⟨hp, stripOdds _ a m ⟨_, e⟩⟩

theorem realize {ns : List Nat} {m : Nat} (h : 0 < m ∧ 2^cost ns ∣ m) :
    Feasible ns m := by
  obtain ⟨hp,k,rfl⟩ := h
  let doCopy := fun _ : Nat => sample ns
  let ys := (List.range k).flatMap doCopy
  have hy : ys.length = 2^cost ns * k := by
    rw [show ys = _ from rfl, gridLength (List.range k) doCopy (2^cost ns)
      (fun _ _ => sampleSize ns), List.length_range, Nat.mul_comm]
  refine ⟨ys, ⟨hy.symm ▸ hp, ?_⟩, hy⟩
  intro q
  have hl : hits (List.range k) (fun _ => true) = k := by
    rw [hitsAll (by intros; rfl), List.length_range]
  have hh : hits ys q = k * hits (sample ns) q := by
    unfold ys
    rw [grid _ _ q (fun _ => true) (hits (sample ns) q) (fun _ _ => rfl), hl]
  rw [hh, hy, ← sampleSize, Nat.mul_comm (sample ns).length, Nat.mul_left_comm,
    (represents ns).2, Nat.mul_assoc]

theorem complete (ns : List Nat) (m : Nat) :
    Feasible ns m ↔ 0 < m ∧ 2^cost ns ∣ m :=
  ⟨fun h => obstruct (forget h), realize⟩

theorem oneQuestion (ns : List Nat) (m : Nat) : Terminal ns m ↔ Feasible ns m :=
  ⟨fun h => realize (obstruct h), forget⟩

theorem firstHit (p : Nat → Bool) {k n : Nat} (hk : k < n) (yes : p k = true)
    (no : ∀ i, i < k → p i ≠ true) : (List.range n).find? p = some k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : (List.range k).find? p = none :=
    List.find?_eq_none.mpr fun i hi => no i (List.mem_range.mp hi)
  rw [List.range_add, List.range_succ, List.find?_append, List.find?_append, hf,
    List.find?_cons_of_pos yes]
  rfl

theorem optimum (ns : List Nat) : price ns = 2^cost ns := by
  classical
  have hu : 2^cost ns ≤ (pool ns).length := by
    rw [fullSize, account]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold price
  rw [firstHit _ (Nat.lt_succ_of_le hu)]
  · rfl
  · exact decide_eq_true ((complete ns _).mpr ⟨Nat.pow_pos (by decide), Nat.dvd_refl _⟩)
  · intro i hi hp
    have hd := (complete ns i).mp (of_decide_eq_true hp)
    exact Nat.not_le_of_gt hi (Nat.le_of_dvd hd.1 hd.2)

end ReturnLaw

/- ReturnMinimum.lean -/
namespace ReturnLaw

def ExactMinimum (ns : List Nat) (m : Nat) : Prop :=
  Feasible ns m ∧ Terminal ns m ∧ 0 < m ∧
  (∀ k, Terminal ns k ↔ 0 < k ∧ m ∣ k) ∧
  ∀ k, Feasible ns k ↔ 0 < k ∧ m ∣ k

theorem leastPrice (ns : List Nat) : ExactMinimum ns (price ns) := by
  have f : Feasible ns (price ns) := ⟨sample ns, represents ns,
    (sampleSize ns).trans (optimum ns).symm⟩
  have t := forget f
  refine ⟨f,t,t.1,?_,?_⟩
  · intro k
    rw [oneQuestion, optimum, complete]
  · intro k
    rw [optimum, complete]

theorem minAgainst {ns : List Nat} {k : Nat} (e : Terminal ns k) : price ns ≤ k :=
  Nat.le_of_dvd e.1 (((leastPrice ns).2.2.2.1 k).mp e).2

theorem atLeastHalf {n : Nat} : 2^n ≤ price [n] := by
  rw [optimum]
  change 2^n ≤ 2^(2*n-ones n+0)
  exact Nat.pow_le_pow_right (by decide) (by have := digitLimit n; omega)

theorem includes {n : Nat} {ns : List Nat} (e : n ∈ ns) : price [n] ∣ price ns := by
  rw [optimum, optimum]
  apply Nat.pow_dvd_pow
  unfold cost
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have p := List.mem_map_of_mem (f:=fun j => 2*j-ones j) e
  generalize (List.map _ ns) = l at *
  induction l with
  | nil => cases p
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp p with h|h
    · exact Nat.le_trans (Nat.le_of_eq h) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem moreQuestions {n : Nat} {ns : List Nat} (e : n ∈ ns) : price [n] ≤ price ns :=
  Nat.le_of_dvd (leastPrice ns).2.2.1 (includes e)

end ReturnLaw

/- ReturnExample.lean -/
namespace ReturnLaw

set_option maxRecDepth 4096 in
/-- Four tosses on one walk, six on the other. -/
theorem examplePair :
    (pool [3,2]).length = 1024 ∧ hits (pool [3,2]) allHome = 120 ∧
    (sample [3,2]).length = 128 ∧ hits (sample [3,2]) allHome = 15 ∧
    ExactMinimum [3,2] 128 := by
  have e : hits (pool [3,2]) allHome = 120 := by
    rw [finalStep, finalStep]
    decide +kernel
  have w : ones 3 = 2 := by
    rw [show 3 = 2 * 1 + 1 from rfl, onesOdd, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have v : ones 2 = 1 := by
    rw [show 2 = 2*1 from rfl, onesEven, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have z : 2^cost [3,2] = 128 := by
    change 2^(2*3-ones 3+(2*2-ones 2+0)) = 128
    rw [w,v]
  have d : 2^savings [3,2] = 8 := by
    change 2^(ones 3+(ones 2+0)) = 8
    rw [w,v]
  have u := scaled [3,2] allHome
  rw [e,d] at u
  have f := leastPrice [3,2]
  rw [optimum,z] at f
  exact ⟨by rw [fullSize]; rfl,e,(sampleSize _).trans z,by omega,f⟩

end ReturnLaw

/- ReturnWalk.lean -/
namespace ReturnLaw

theorem coverTape {n : Nat} {w : Tape} : w ∈ words n ↔ w.length = n := by
  refine ⟨tapeLength,?_⟩
  intro e
  subst n
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    rw [List.length_cons, words]
    cases b with
    | false => exact List.mem_append_left _ (List.mem_map_of_mem ih)
    | true => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem prependNodup (b : Bool) {xs : List Tape} (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih nd⟩
    intro bad
    obtain ⟨t,ht,he⟩ := List.mem_map.mp bad
    exact no ((List.cons.inj he).2 ▸ ht)

theorem uniqueTape (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨prependNodup false ih, prependNodup true ih, ?_⟩
    intro a ha b hb e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.noConfusion (List.cons.inj e).1

/-- Signed displacement from the starting point. -/
def position : Tape → Int
  | [] => 0
  | true :: w => position w + 1
  | false :: w => position w - 1

theorem displacement (w : Tape) : position w = 2 * (heads w : Int) - (w.length : Int) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [position, heads] <;> omega

theorem noOdd {w : Tape} {i : Nat} (h : 2*i+1 ≤ w.length) :
    position (w.take (2*i+1)) ≠ 0 := by
  rw [displacement, List.length_take, Nat.min_eq_left h]
  omega

theorem recordsWalk {n i : Nat} {w : Tape} (h : w ∈ words (2*n)) (hi : i < n) :
    (report n w)[i]? = some true ↔ position (w.take (2*(i+1))) = 0 := by
  rw [getReport hi, Option.some.injEq, home, decide_eq_true_eq,
    displacement, List.length_take, Nat.min_eq_left (by have := tapeLength h; omega)]
  omega

theorem atEnd {n : Nat} {w : Tape} (h : w ∈ words (2*n)) :
    lastHome (report n w) = true ↔ position w = 0 := by
  rw [lastReturn n w (tapeLength h), decide_eq_true_eq, displacement, tapeLength h]
  omega

end ReturnLaw

/- ReturnRoute.lean -/
namespace ReturnLaw

/-- Apply exactly two moves per requested return bit. The previous bit
records whether the current position is 0 (true) or 2 (false). -/
def route (prev : Bool) : Tape → Tape
  | [] => []
  | b :: bs => prev :: (!b) :: route b bs

theorem routeLength (prev : Bool) (bs : Tape) :
    (route prev bs).length = 2*bs.length := by
  induction bs generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    rw [route,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

theorem routeHeads (prev : Bool) (bs : Tape) (i : Nat) (hi : i < bs.length) :
    (!prev).toNat + heads ((route prev bs).take (2*(i+1))) =
      i+1 + (!bs[i]).toNat := by
  induction bs generalizing prev i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      cases prev <;> cases b <;> rfl
    | succ i =>
      have e := ih b i (by simpa using hi)
      rw [route,show 2*(i.succ+1) = (2*(i+1)).succ.succ by omega,
        List.take_succ_cons, List.take_succ_cons, heads, heads, List.getElem_cons_succ]
      cases prev <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_false, Bool.toNat_true]
        <;> omega

theorem replay (bs : Tape) : report bs.length (route true bs) = bs := by
  unfold report
  apply List.ext_getElem
  · simp
  intro i hi he
  rw [List.getElem_map,List.getElem_range,home]
  have a := routeHeads true bs i he
  simp only [Bool.not_true, Bool.toNat_false, Nat.zero_add] at a
  rw [a]
  cases bs[i] <;> simp

theorem allTickets (ns : List Nat) (t : Ticket) :
    t ∈ pool ns ↔ t.map List.length = ns := by
  constructor
  · induction ns generalizing t with
    | nil => simp [pool]
    | cons n ns ih =>
      intro h
      obtain ⟨w,_,e⟩ := List.mem_flatMap.mp h
      obtain ⟨ys,y,rfl⟩ := List.mem_map.mp e
      rw [List.map_cons,ih ys y]
      simp [report]
  · intro e
    subst ns
    induction t with
    | nil => simp [pool]
    | cons bs t ih =>
      rw [List.map_cons,pool]
      have h : route true bs ∈ words (2 * bs.length) :=
        coverTape.mpr (routeLength true bs)
      exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,ih,by rw [replay]⟩⟩

private theorem hitPos (ys : List Ticket) (t : Ticket) :
    0 < hits ys (fun row => decide (row = t)) ↔ t ∈ ys := by
  rw [hits, List.length_pos_iff_exists_mem]
  simp

theorem exactSupport {ns : List Nat} {ys : List Ticket} (e : Exact (pool ns) ys)
    (t : Ticket) : t ∈ ys ↔ t.map List.length = ns := by
  have u : 0 < (pool ns).length := by
    rw [List.length_pos_iff_exists_mem]
    refine ⟨ns.map (fun n => List.replicate n false), (allTickets _ _).mpr ?_⟩
    simp [List.map_map,Function.comp_def]
  rw [← allTickets, ← hitPos, ← hitPos]
  have h := e.2 (fun row => decide (row = t))
  have v := congrArg (fun n => 0 < n) h
  change (0 < _ * _) = (0 < _ * _) at v
  have pos {a b : Nat} (hb : 0 < b) : 0 < a*b ↔ 0 < a := by
    cases a with
    | zero => simp
    | succ a => exact iff_of_true (Nat.mul_pos (Nat.succ_pos _) hb) (Nat.succ_pos _)
  rw [pos e.1, pos u] at v
  exact iff_of_eq v.symm

end ReturnLaw

/- ClockCount.lean -/
/-!
An independent check of the first layer and all later layer sizes.
Nothing here evaluates a network signal or uses the earlier records.
-/

namespace ReturnLaw.Clock

private theorem blockLength {α β : Type _} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem crossLength (gs : List Gate.{16}) (xs : List Signal.{16}) :
    (cross gs xs).length = gs.length * xs.length^4 := by
  unfold cross
  refine blockLength gs _ _ ?_
  intro g
  rw [show xs.length^4 = xs.length * (xs.length * (xs.length * xs.length)) by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]]
  refine blockLength xs _ _ ?_
  intro a
  refine blockLength xs _ _ ?_
  intro b
  refine blockLength xs _ _ ?_
  intro c
  exact List.length_map _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem paletteCounts :
    basics.length = 59 ∧ singles.flatten.length = 489 ∧
    doubles.flatten.flatten.length = 3332 ∧
    palette.seeds.length = 3880 ∧ palette.gates.length = 768 := by
  decide +kernel

def wireCount : Nat → Nat
  | 0 => 3881
  | k+1 => wireCount k + 769 * (wireCount k)^4

theorem numberOfWalks (k : Nat) : (lengths palette k).length = wireCount k := by
  unfold lengths
  rw [List.length_map]
  obtain ⟨_,_,_,s,g⟩ := paletteCounts
  induction k with
  | zero =>
    rw [network,List.length_cons,s,wireCount]
  | succ k ih =>
    rw [network, List.length_append, crossLength, ih, List.length_cons, g, wireCount]

theorem oneLayer : (lengths palette 1).length = 174462025678253130 := by
  rw [numberOfWalks]
  decide +kernel

end ReturnLaw.Clock

namespace ReturnLaw.Transfer
open Clock TreeColors
noncomputable section

def bank := lengths palette first

theorem fullMinimum : ExactMinimum bank hundredSeventhEntry :=
  leastPrice bank

theorem exactSize : hundredSeventhEntry = 2^cost bank := optimum bank

end
end ReturnLaw.Transfer

namespace TreeColors
open ReturnLaw ReturnLaw.Transfer

theorem hundredSeventhMinimum :
    ExactMinimum ReturnLaw.Transfer.bank hundredSeventhEntry := fullMinimum

end TreeColors

/- CoinTrees107.lean -/
namespace ReturnLaw.Fair

inductive Tree (α : Type) where
  | stop (answer : α)
  | toss (tails heads : Tree α)

variable {α : Type}

def height : Tree α → Nat
  | .stop _ => 0
  | .toss l r => max (height l) (height r) + 1

/-- An early answer ignores the remaining coin flips. The fallback on
empty input to an internal node is unreachable under the height bound. -/
def run : Tree α → Tape → α
  | .stop a, _ => a
  | .toss l r, bits =>
    if bits.headD false then run r bits.tail else run l bits.tail

/-- The operational version can signal that the coins ran out. -/
def supply : Tree α → Tape → Option α
  | .stop a, _ => some a
  | .toss _ _, [] => none
  | .toss l _, false :: bits => supply l bits
  | .toss _ r, true :: bits => supply r bits

theorem enoughCoins (t : Tree α) (bits : Tape) (h : height t ≤ bits.length) :
    supply t bits = some (run t bits) := by
  induction t generalizing bits with
  | stop a => rfl
  | toss l r il ir =>
    rw [height] at h
    cases bits with
    | nil => simp at h
    | cons x bs =>
      rw [List.length_cons, Nat.succ_le_succ_iff, Nat.max_le] at h
      cases x
      · exact il bs h.1
      · exact ir bs h.2

def table (b : Nat) (t : Tree α) := (words b).map (run t)

theorem entries (b : Nat) (t : Tree α) : (table b t).length = 2^b := by
  rw [table, List.length_map, wordsLength]

theorem splitTable (b : Nat) (l r : Tree α) :
    table (b+1) (.toss l r) = table b l ++ table b r := by
  simp [table, words, List.map_map, Function.comp_def, run]

/-- Compile any ordered deck of the right size into a toss tree. -/
theorem build (b : Nat) {ys : List α} (h : ys.length = 2^b) :
    ∃ t : Tree α, height t ≤ b ∧ table b t = ys := by
  induction b generalizing ys with
  | zero =>
    rw [Nat.pow_zero, List.length_eq_one_iff] at h
    obtain ⟨a,rfl⟩ := h
    exact ⟨.stop a, Nat.le_refl _, rfl⟩
  | succ b ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨l,hl,el⟩ := ih (ys := ys.take (2^b)) (by rw [List.length_take]; omega)
    obtain ⟨r,hr,er⟩ := ih (ys := ys.drop (2^b)) (by rw [List.length_drop]; omega)
    refine ⟨.toss l r, Nat.succ_le_succ (Nat.max_le.mpr ⟨hl,hr⟩), ?_⟩
    rw [splitTable, el, er, List.take_append_drop]

def full (ns : List Nat) (b : Nat) : Prop :=
  ∃ t : Tree Ticket, height t ≤ b ∧ Exact (pool ns) (table b t)

def lastOnly (ns : List Nat) (b : Nat) : Prop :=
  ∃ t : Tree Bool, height t ≤ b ∧
    hits (pool ns) allHome * 2^b = hits (table b t) id * (pool ns).length

theorem fullSizeIff (ns : List Nat) (b : Nat) :
    full ns b ↔ Feasible ns (2^b) := by
  constructor
  · rintro ⟨t,_,h⟩
    exact ⟨_,h,entries b t⟩
  · rintro ⟨ys,e,h⟩
    obtain ⟨t,l,w⟩ := build b h
    exact ⟨t,l,w.symm ▸ e⟩

theorem finalSizeIff (ns : List Nat) (b : Nat) :
    lastOnly ns b ↔ Terminal ns (2^b) := by
  constructor
  · rintro ⟨t,_,h⟩
    refine ⟨Nat.pow_pos (by decide),_,?_,h⟩
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (entries b t))
  · intro term
    obtain ⟨ys,e,h⟩ := (oneQuestion ns _).mp term
    obtain ⟨t,l,w⟩ := build b (ys := ys.map allHome) (by rw [List.length_map,h])
    refine ⟨t,l,?_⟩
    rw [w, hitsMap, ← h]
    exact e.2 _

theorem bitPrice (ns : List Nat) (b : Nat) :
    (full ns b ↔ cost ns ≤ b) ∧ (lastOnly ns b ↔ cost ns ≤ b) := by
  have c : Feasible ns (2^b) ↔ cost ns ≤ b := by
    rw [complete]
    constructor
    · rintro ⟨p,d⟩
      exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_dvd p d)
    · intro le
      exact ⟨Nat.pow_pos (by decide), Nat.pow_dvd_pow _ le⟩
  exact ⟨(fullSizeIff ns b).trans c,
    (finalSizeIff ns b).trans ((oneQuestion ns _).trans c)⟩

theorem threshold {m : Nat} {ns : List Nat} (e : 2^m ≤ price ns) :
    m ≤ cost ns ∧ (∀ b, lastOnly ns b → m ≤ b) ∧
    (∀ z, Terminal ns z → 2^m ∣ z) ∧ 2^m ∣ price ns := by
  rw [optimum] at e ⊢
  have le : m ≤ cost ns := (Nat.pow_le_pow_iff_right (by decide)).mp e
  refine ⟨le, fun b h => Nat.le_trans le ((bitPrice _ b).2.mp h),
    fun z h => Nat.dvd_trans (Nat.pow_dvd_pow 2 le) ?_, Nat.pow_dvd_pow _ le⟩
  exact ((complete ns z).mp ((oneQuestion ns z).mp h)).2

/-- An actual tree for the four-step example. It can answer on the first coin. -/
def tiny : Tree Bool :=
  .toss (.toss (.stop true) (.toss (.stop true) (.stop false))) (.stop false)

theorem early :
    height tiny = 3 ∧ supply tiny [true] = some false ∧
    supply tiny [false] = none ∧ hits (table 3 tiny) id = 3 ∧
    lastOnly [2] 3 ∧ ¬lastOnly [2] 2 := by
  have c : cost [2] = 3 := by
    have o : ones 2 = 1 := by
      rw [show 2 = 2*1 from rfl, onesEven, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
    change 2*2 - ones 2 + 0 = 3
    rw [o]
  refine ⟨rfl,rfl,rfl,by decide +kernel,⟨tiny, by decide +kernel, by decide +kernel⟩,?_⟩
  rw [(bitPrice _ _).2,c]
  decide

theorem seven (b : Nat) :
    (full [3,2] b ↔ 7 ≤ b) ∧ (lastOnly [3,2] b ↔ 7 ≤ b) := by
  have x : ones 3 = 2 := by
    rw [show 3 = 2*1+1 from rfl, onesOdd, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have y : ones 2 = 1 := by
    rw [show 2 = 2*1 from rfl, onesEven, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have c : cost [3,2] = 7 := by
    change 2*3-ones 3 + (2*2-ones 2 + 0) = 7
    rw [x, y]
  rw [← c]
  exact bitPrice _ _

end ReturnLaw.Fair

/-!
Exact mean cost for the single question "Do all walks finish at home?"
The mean over all possible tapes of the tree's height is total / 2^height.
We state the optimum as an integer equality and compare by cross multiplication.
-/

namespace ReturnLaw.Fair

/-- Count the actual reads. Unlike a padded path, a leaf costs no tosses. -/
def paid : Tree Bool → Tape → Nat
  | .stop _, _ => 0
  | .toss _ _, [] => 0
  | .toss l _, false :: bs => paid l bs + 1
  | .toss _ r, true :: bs => paid r bs + 1

def volume (b : Nat) (t : Tree Bool) : Nat := ((words b).map (paid t)).sum

private theorem tick (xs : List Tape) (t : Tree Bool) :
    (xs.map fun s => paid t s + 1).sum = (xs.map (paid t)).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem atLeaf (b : Nat) (c : Bool) : volume b (.stop c) = 0 := by
  unfold volume
  generalize words b = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,paid,ih]

theorem splitCost (b : Nat) (l r : Tree Bool) :
    volume (b+1) (.toss l r) = 2^(b+1) + volume b l + volume b r := by
  unfold volume
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map]
  simp only [Function.comp_def, paid, tick, wordsLength, Nat.pow_succ]
  omega

/-- At least one path goes all the way down. At level i on that path,
at least a fraction 1 / 2^i of the tapes have to read the next toss. -/
theorem longest (t : Tree Bool) : 2 * 2^height t ≤ volume (height t) t + 2 := by
  induction t with
  | stop x => rw [height, atLeaf]; decide
  | toss l r hl hr =>
    rw [height, splitCost, Nat.pow_succ]
    rcases Nat.le_total (height l) (height r) with h|h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega

/-- Construct an answer with k successful tapes out of 2^b. At most one
branch of each toss can lead to another toss. -/
def oneBranch : Nat → Nat → Tree Bool
  | 0, k => .stop (decide (k = 1))
  | b+1, k =>
    if k ≤ 2^b then .toss (.stop false) (oneBranch b k)
    else .toss (.stop true) (oneBranch b (k - 2^b))

private theorem no (b : Nat) : hits (table b (.stop false)) id = 0 := by
  rw [table, hitsMap]
  exact hitsNone fun _ _ => by simp [run]

private theorem yes (b : Nat) : hits (table b (.stop true)) id = 2^b := by
  rw [table,hitsMap, hitsAll, wordsLength]
  intro x _
  rfl

theorem branchCount (b k : Nat) (bound : k ≤ 2^b) :
    height (oneBranch b k) = b ∧ hits (table b (oneBranch b k)) id = k ∧
    volume b (oneBranch b k) + 2 = 2 * 2^b := by
  induction b generalizing k with
  | zero =>
    rw [Nat.pow_zero] at bound
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> decide
  | succ b ih =>
    rw [Nat.pow_succ] at bound
    rw [oneBranch,Nat.pow_succ]
    split
    · next h =>
      obtain ⟨ht,ct,vol⟩ := ih k h
      rw [height,height,ht, Nat.zero_max,splitTable,hitsAppend,no,Nat.zero_add,ct,
          splitCost,atLeaf,Nat.pow_succ]
      omega
    · next h =>
      obtain ⟨ht,ct,vol⟩ := ih (k - 2^b) (by omega)
      rw [height,height,ht,Nat.zero_max,splitTable,hitsAppend,yes,ct,
          splitCost,atLeaf,Nat.pow_succ]
      omega

/-- Agreement with the endpoint event, evaluated on the actual height. -/
def agrees (ns : List Nat) (t : Tree Bool) : Prop :=
  hits (pool ns) allHome * 2^height t = hits (table (height t) t) id * (pool ns).length

/-- The fraction (2m - 2)/m is attained and is no larger than the
mean of any admissible tree. All denominators are positive. -/
def BestMean (ns : List Nat) (m : Nat) : Prop :=
  0 < m ∧
  (∃ t, agrees ns t ∧ 2^height t = m ∧ volume (height t) t = 2*m-2) ∧
  ∀ u, agrees ns u → (2*m-2) * 2^height u ≤ volume (height u) u * m

private theorem compareRates {m q v : Nat} (hm : 0 < m) (hmq : m ≤ q)
    (h : 2*q ≤ v+2) : (2*m-2) * q ≤ v*m := by
  have a := Nat.mul_le_mul_right m h
  rw [Nat.add_mul, Nat.mul_right_comm 2 q m] at a
  have b : 2*m*q = (2*m-2)*q + 2*q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ 2*m)]
  omega

theorem meanMinimum (ns : List Nat) : BestMean ns (price ns) := by
  have h := (leastPrice ns).2.1
  rw [optimum] at h ⊢
  obtain ⟨p,k,hk,eq⟩ := h
  obtain ⟨dep,count,used⟩ := branchCount (cost ns) k hk
  refine ⟨p,⟨oneBranch (cost ns) k,?_,?_,?_⟩,?_⟩
  · rw [agrees,dep,count,eq]
  · rw [dep]
  · rw [dep]; omega
  · intro u hu
    have low := ((bitPrice ns _).2.mp ⟨u,Nat.le_refl _,hu⟩)
    exact compareRates p (Nat.pow_le_pow_right (by decide) low) (longest u)

/-- The number in the catalogue is the exact denominator parameter:
the least expected cost of the final bit is 2 - 2/A_107. -/
theorem mean107 : BestMean ReturnLaw.Transfer.bank TreeColors.hundredSeventhEntry :=
  meanMinimum ReturnLaw.Transfer.bank

theorem smallMean : BestMean [3,2] 128 := by
  have eq : cost [3,2] = 7 :=
    Nat.le_antisymm ((bitPrice [3,2] 7).2.mp ((seven 7).2.mpr (Nat.le_refl _)))
      ((seven _).2.mp ((bitPrice [3,2] _).2.mpr (Nat.le_refl _)))
  have m := meanMinimum [3,2]
  rw [optimum, eq] at m
  exact m

private theorem compareParameters {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : (2*m-2)*n ≤ (2*n-2)*m) : m ≤ n := by
  have a : 2*m*n = (2*m-2)*n + 2*n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ 2*m)]
  have b : 2*n*m = (2*n-2)*m + 2*m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ 2*n)]
  rw [Nat.mul_right_comm 2 n m] at b
  omega

private theorem leastParameter {ns : List Nat} {m n : Nat}
    (h : BestMean ns m) (g : BestMean ns n) : m ≤ n := by
  obtain ⟨t,e,a,b⟩ := g.2.1
  have p := h.2.2 t e
  rw [a,b] at p
  exact compareParameters h.1 g.1 p

theorem identifies (ns : List Nat) (m : Nat) : BestMean ns m ↔ m = price ns := by
  have h := meanMinimum ns
  exact ⟨fun p => Nat.le_antisymm (leastParameter p h) (leastParameter h p),
    fun e => e.symm ▸ h⟩

theorem identifies107 (m : Nat) :
    BestMean ReturnLaw.Transfer.bank m ↔ m = TreeColors.hundredSeventhEntry :=
  identifies _ m

/-- Extra depth would force a strictly higher average. -/
theorem bestDepth {ns : List Nat} {t : Tree Bool} (e : agrees ns t)
    (h : volume (height t) t * price ns ≤ (2*price ns-2)*2^height t) :
    height t = cost ns := by
  have p : 0 < 2^height t := Nat.pow_pos (by decide)
  have a := Nat.mul_le_mul_right (price ns)
    (show 2 * 2^height t - 2 ≤ volume (height t) t from
      Nat.sub_le_iff_le_add.mpr (longest t))
  have l := compareParameters p (leastPrice ns).2.2.1 (Nat.le_trans a h)
  rw [optimum] at l
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l)
    ((bitPrice ns _).2.mp ⟨t,Nat.le_refl _,e⟩)

end ReturnLaw.Fair

#print axioms ReturnLaw.recordsWalk
#print axioms ReturnLaw.atEnd
#print axioms ReturnLaw.exactSupport
#print axioms ReturnLaw.exactCenter
#print axioms ReturnLaw.multiplicity
#print axioms ReturnLaw.finalSharp
#print axioms ReturnLaw.represents
#print axioms ReturnLaw.complete
#print axioms ReturnLaw.oneQuestion
#print axioms ReturnLaw.optimum
#print axioms ReturnLaw.leastPrice
#print axioms ReturnLaw.examplePair
#print axioms ReturnLaw.Clock.numberOfWalks
#print axioms ReturnLaw.Clock.oneLayer
#print axioms ReturnLaw.Transfer.exactSize
#print axioms TreeColors.hundredSeventhMinimum
#print axioms ReturnLaw.Fair.enoughCoins
#print axioms ReturnLaw.Fair.entries
#print axioms ReturnLaw.Fair.build
#print axioms ReturnLaw.Fair.fullSizeIff
#print axioms ReturnLaw.Fair.finalSizeIff
#print axioms ReturnLaw.Fair.bitPrice
#print axioms ReturnLaw.Fair.threshold
#print axioms ReturnLaw.Fair.early
#print axioms ReturnLaw.Fair.seven
#print axioms ReturnLaw.Fair.splitCost
#print axioms ReturnLaw.Fair.longest
#print axioms ReturnLaw.Fair.branchCount
#print axioms ReturnLaw.Fair.meanMinimum
#print axioms ReturnLaw.Fair.mean107
#print axioms ReturnLaw.Fair.smallMean
#print axioms ReturnLaw.Fair.identifies
#print axioms ReturnLaw.Fair.identifies107
#print axioms ReturnLaw.Fair.bestDepth
