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
