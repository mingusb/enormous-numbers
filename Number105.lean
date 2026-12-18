import Init

/- Independent definition of record 105. -/

/- FusionAtoms.lean -/
/-! The material in the interaction system. A particle responds to a
list of samples. A sample may be a space, a point in a space, an
ordered pair of samples or a blank. No decoding of programs is used. -/

namespace Fusion
open Classical
noncomputable section

inductive Dot where
  | blank
  | space (A : Type 8)
  | point {A : Type 8} (a : A)
  | pair (x y : Dot)

abbrev Samples := List Dot
abbrev Particle := Samples → Dot
abbrev Reaction := Particle → Particle → Particle
abbrev Rate := Nat → Nat

def one (x : Dot) : Particle := fun _ => x
def emit (x : Dot) : Reaction := fun _ _ => one x
def touch (u : Dot → Dot) : Reaction := fun f _ s => u (f s)
def cross (u : Dot → Dot → Dot) : Reaction := fun f g s => u (f s) (g s)

def ifPoint (A : Type 8) (d : Dot) (f : A → Dot) : Dot :=
  if h : ∃ x : A, Dot.point x = d then f (choose h) else .blank

def ifMap (A B : Type 8) (p : A → Dot) : Dot :=
  if h : ∃ f : A → B, ∀ x, Dot.point (f x) = p x then
    .point (choose h)
  else .blank

def first : Reaction := fun _ _ s => s.headD .blank
def shift : Reaction := fun f _ s => f s.tail
def bind : Reaction := fun f g s =>
  match f s with
  | .pair (.space A) (.space B) => ifMap A B (fun a => g (.point a :: s))
  | _ => .blank

def arrows : Dot → Dot → Dot
  | .space A, .space B => .space (A → B)
  | _, _ => .blank

def evaluate : Dot → Dot → Dot
  | .pair (.space B) f, .point (A:=A) x => ifPoint (A → B) f fun g => .point (g x)
  | _, _ => .blank

abbrev Ground (X : Type) := ULift.{8} X
def natural (x : Nat) := Dot.point (ULift.up.{8} x)
def truth (p : Prop) := Dot.point (ULift.up.{8} p)
def fixed (x : Nat → Nat) := Dot.point (fun n : Ground Nat => ULift.up.{8} (x n.down))

def inverseTest (d : Dot) := truth (d ≠ truth True)
def same (a b : Dot) := truth (a = b)
def decideAt : Dot → Dot → Dot
  | a, .pair u v => if a = truth True then u else v
  | _, _ => .blank

def every : Reaction := fun f g s =>
  match f s with
  | .space A => truth (∀ x : A, g (.point x :: s) = truth True)
  | _ => .blank

def singleton : Reaction := fun f g s =>
  match f s with
  | .space A =>
    if h : ∃ x : A, g (.point x :: s) = truth True then .point (choose h)
    else .blank
  | _ => .blank

def basic : List Reaction :=
  [first, shift, cross Dot.pair, cross arrows, cross evaluate, bind,
   emit (.space (Ground Nat)), emit (.space (Ground Prop)),
   emit (natural 0), emit (fixed Nat.succ), emit (truth True),
   touch inverseTest, cross same, cross decideAt, every, singleton]

end
end Fusion

/- FusionKinetics.lean -/
/-! A deterministic version of binary coagulation. Multiplicities are
retained. The two reagents play different roles. Every ordered pair can
produce one copy of the product in each reaction channel. -/

namespace Fusion
open Classical
noncomputable section

abbrev Medium := List Reaction

def pulse (d : Medium) (c : List Particle) : List Particle :=
  c ++ c.flatMap fun f => c.flatMap fun g => d.map fun r => r f g

def cloud (d : Medium) (u v : Rate) : Nat → List Particle
  | 0 => [one (fixed u), one (fixed v)]
  | i+1 => pulse d (cloud d u v i)

def amount (a : Particle) (i : Nat) : Nat :=
  if h : ∃ f : Rate, fixed f = a [] then choose h i else 0

def yieldAt (c : List Particle) (i : Nat) := (c.map fun a => amount a i).sum

def joint (d : Medium) (u v : Rate) : Rate :=
  fun n => 2^(n+1 + yieldAt (cloud d u v n) n)

/-- At size k+2 include every ordered split into two positive sizes.
Index k denotes groups of size k+1. -/
def collect (k : Nat) (g : Nat → Rate) : Rate :=
  fun n => ((List.range (k+1)).map fun i => g i n).sum

def population (d : Medium) : Nat → Rate
  | 0 => Nat.succ
  | k+1 => collect k fun i =>
      if _h : i ≤ k then joint d (population d i) (population d (k-i)) else id
termination_by i => i

/-- Give each ordered channel pair a switch. The number of switch
patterns determines the first experiment. Use its total as the
index and the exposure for a second experiment. -/
def patterns (d : Medium) := 2 ^ (d.length * d.length)
def runAt (d : Medium) (n : Nat) := population d n n
def volume (d : Medium) := runAt d (runAt d (patterns d))

end
end Fusion

/- FusionSpaces.lean -/
/-! Two samples can form a product, a chain of entries, a restricted
space or a family indexed by the natural numbers. These reactions are
polymorphic. The same channel acts on every space. -/

namespace Fusion
open Classical
noncomputable section

def pairSpace : Dot → Dot → Dot
  | .space A, .space B => .space (A × B)
  | _, _ => .blank
def pairPoint : Dot → Dot → Dot
  | .point x, .point y => .point (x,y)
  | _, _ => .blank
def splitPoint (side : Bool) : Dot → Dot → Dot
  | .pair (.space A) (.space B), z => ifPoint (A × B) z fun p =>
      if side then .point p.1 else .point p.2
  | _, _ => .blank
def chainSpace : Dot → Dot
  | .space A => .space (List A)
  | _ => .blank
def empty : Dot → Dot
  | .space A => .point ([] : List A)
  | _ => .blank
def insert : Dot → Dot → Dot
  | .point (A:=A) x, y => ifPoint (List A) y fun v => .point (x :: v)
  | _, _ => .blank

def cut : Dot → Dot → Dot
  | .space A, p => ifPoint (A → Ground Prop) p fun b =>
      .space {x // (b x).down}
  | _, _ => .blank
def select : Dot → Dot → Dot
  | p, .point (A:=A) x => ifPoint (A → Ground Prop) p fun b =>
      if h : (b x).down then .point (⟨x,h⟩ : {a // (b a).down}) else .blank
  | _, _ => .blank
def forget : Dot → Dot → Dot
  | .pair (.space A) p, y => ifPoint (A → Ground Prop) p fun b =>
      ifPoint {x // (b x).down} y fun z => .point z.val
  | _, _ => .blank

def fiber (a : Particle) (s : Samples) (n : Nat) : Type 8 :=
  match a (natural n :: s) with
  | .space A => A
  | _ => Ground Unit

def series : Reaction := fun a _ s => .space ((n : Nat) → fiber a s n)

def tabulate : Reaction := fun a b s =>
  if h : ∃ f : (n : Nat) → fiber a s n, ∀ n, Dot.point (f n) = b (natural n :: s)
  then .point (choose h) else .blank

def inspect : Reaction := fun a b s =>
  match b s with
  | .pair f i => ifPoint ((n : Nat) → fiber a s n) f fun g =>
      ifPoint (Ground Nat) i fun t => .point (g t.down)
  | _ => .blank

def structures : List Reaction :=
  [cross pairSpace, cross pairPoint, cross (splitPoint true), cross (splitPoint false),
   touch chainSpace, touch empty, cross insert, cross cut, cross select,
   cross forget, series, tabulate, inspect]

end
end Fusion

/- FusionShapes.lean -/
/-! Spaces of labelled arrangements. The labels and the number of
constituents are independent. Empty label spaces disable a shape.
There is no numerical evaluation or traversal attached to a shape. -/

namespace Fusion
noncomputable section

inductive Shape (A B C D : Type 8) where
  | atom (x : A)
  | pendant (y : B) (s : Shape A B C D)
  | bridge (z : C) (s t : Shape A B C D)
  | spray (w : D) (parts : Nat → Shape A B C D)

def alternative : Dot → Dot → Dot
  | .space A, .space B => .space (Sum A B)
  | _, _ => .blank

def leftIn : Dot → Dot → Dot
  | .point (A:=A) a, .space B => .point (Sum.inl a : Sum A B)
  | _, _ => .blank

def rightIn : Dot → Dot → Dot
  | .space A, .point (A:=B) b => .point (Sum.inr b : Sum A B)
  | _, _ => .blank

def withFour (f : (A B C D : Type 8) → Dot) : Dot → Dot
  | .pair (.pair (.space A) (.space B)) (.pair (.space C) (.space D)) => f A B C D
  | _ => .blank

def shapes : List Reaction :=
  [emit (.space (Ground Empty)), emit (.space (Ground Unit)),
   emit (.point (ULift.up.{8} ())), cross alternative, cross leftIn, cross rightIn,
   touch (withFour fun A B C D => .space (Shape A B C D)),
   touch (withFour fun A B C D => .point (@Shape.atom A B C D)),
   touch (withFour fun A B C D => .point (@Shape.pendant A B C D)),
   touch (withFour fun A B C D => .point (@Shape.bridge A B C D)),
   touch (withFour fun A B C D =>
     .point (fun w (f : Ground Nat → Shape A B C D) =>
       Shape.spray w fun i => f (.up i)))]

end
end Fusion

/- FusionVessels.lean -/
/-! A vessel records how the material is stored. The two identities
prevent accidental identification or loss of a possible sample. -/

namespace Fusion
noncomputable section

universe u v w
class Vessel (X : Type u) where
  carrier : Type 8
  put : X → carrier
  get : carrier → X
  back : ∀ x, get (put x) = x
  forth : ∀ x, put (get x) = x

abbrev Bin (X : Type u) [v : Vessel X] := v.carrier
abbrev put {X : Type u} [Vessel X] (x : X) : Bin X := Vessel.put x
abbrev get (X : Type u) [Vessel X] (x : Bin X) : X := Vessel.get x
def name (X : Type u) [Vessel X] := Dot.space (Bin X)
def jar {X : Type u} [Vessel X] (x : X) := Dot.point (put x)
def prepared {X : Type u} [Vessel X] (x : X) := emit (jar x)
def stock (X : Type u) [Vessel X] := emit (name X)

variable {X : Type u} {Y : Type v} {Z : Type w}

@[instance_reducible] def vesselOf [Vessel Y] (f : X → Y) (g : Y → X)
    (a : ∀ x, g (f x) = x) (b : ∀ y, f (g y) = y) : Vessel X where
  carrier := Bin Y
  put x := put (f x)
  get y := g (get Y y)
  back x := by simp only [put,get,Vessel.back,a]
  forth y := by simp only [put,get,b,Vessel.forth]

@[instance_reducible] def ground (X : Type) : Vessel X where
  carrier := Ground X
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel Nat := ground _
instance : Vessel Prop := ground _
instance : Vessel Unit := ground _
instance : Vessel Empty := ground _
instance : Vessel Int := ground _
instance : Vessel Bool := ground _

instance maps [Vessel X] [Vessel Y] : Vessel (X → Y) where
  carrier := Bin X → Bin Y
  put f x := put (f (get X x))
  get g x := get Y (g (put x))
  back f := by funext x; simp only [put,get,Vessel.back]
  forth g := by funext x; simp only [put,get,Vessel.forth]

instance pairs [Vessel X] [Vessel Y] : Vessel (X × Y) where
  carrier := Bin X × Bin Y
  put p := (put p.1,put p.2)
  get p := (get X p.1,get Y p.2)
  back p := by simp only [get,put,Vessel.back]
  forth p := by simp only [get,put,Vessel.forth]

instance choices [Vessel X] [Vessel Y] : Vessel (X ⊕ Y) where
  carrier := Bin X ⊕ Bin Y
  put := Sum.map put put
  get := Sum.map (get X) (get Y)
  back p := by cases p <;> simp [Sum.map,get,put,Vessel.back]
  forth p := by cases p <;> simp [Sum.map,get,put,Vessel.forth]

instance chains [Vessel X] : Vessel (List X) where
  carrier := List (Bin X)
  put := List.map put
  get := List.map (get X)
  back p := by
    induction p with
    | nil => rfl
    | cons x p ih => simp only [List.map_cons,ih,get,put,Vessel.back]
  forth p := by
    induction p with
    | nil => rfl
    | cons x p ih => simp only [List.map_cons,ih,get,put,Vessel.forth]

instance sub [Vessel X] {p : X → Prop} : Vessel (Subtype p) where
  carrier := {x : Bin X // p (get X x)}
  put x := ⟨put x.val, by simp only [get,put,Vessel.back];exact x.property⟩
  get y := ⟨get X y.val, y.property⟩
  back x := Subtype.ext (Vessel.back _)
  forth y := Subtype.ext (Vessel.forth _)

end
end Fusion

/- FusionSamples.lean -/
/-! A packaged sample consists of a space and a point. The levels
are Lean universes. We use all levels strictly below the vessel
universe and every permitted upward change of level. -/

namespace Fusion
open Classical
noncomputable section

abbrev Sample.{u} := (A : Type u) × A
def vial.{u} {A : Type u} (a : A) : Sample.{u} := ⟨A,a⟩

def combine.{u} (a b : Sample.{u}) := vial (a.2,b.2)
def constant.{u} (a : Sample.{u}) := vial (fun _ : a.1 => a.2)
def seriesOf.{u} (X : Type u) := vial ([] : List X)
def pushInto.{u} (a l : Sample.{u}) :=
  if h : l.1 = List a.1 then vial (a.2 :: cast h l.2) else a

def applyAt.{u} (a f : Sample.{u}) (B : Type u) :=
  if h : f.1 = (a.1 → B) then vial (cast h f.2 a.2) else a

def takeUp.{u,v} (a : Sample.{u}) := vial (ULift.up.{v} a.2)
def spaceUp.{u,v} (X : Type u) := ULift.{v} X
def caseUp.{u} (a : Sample.{u}) := vial a
def labelUp.{u} (A : Type u) := vial A

instance : Vessel (Type 0) where
  carrier := ULift.{8} (Type 0)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{0}) where
  carrier := ULift.{8} (Sample.{0})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 1) where
  carrier := ULift.{8} (Type 1)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{1}) where
  carrier := ULift.{8} (Sample.{1})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 2) where
  carrier := ULift.{8} (Type 2)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{2}) where
  carrier := ULift.{8} (Sample.{2})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 3) where
  carrier := ULift.{8} (Type 3)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{3}) where
  carrier := ULift.{8} (Sample.{3})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 4) where
  carrier := ULift.{8} (Type 4)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{4}) where
  carrier := ULift.{8} (Sample.{4})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 5) where
  carrier := ULift.{8} (Type 5)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{5}) where
  carrier := ULift.{8} (Sample.{5})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 6) where
  carrier := ULift.{8} (Type 6)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{6}) where
  carrier := ULift.{8} (Sample.{6})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Type 7) where
  carrier := ULift.{8} (Type 7)
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

instance : Vessel (Sample.{7}) where
  carrier := ULift.{8} (Sample.{7})
  put := ULift.up
  get := ULift.down
  back _ := rfl
  forth _ := rfl

def layer.{u} [Vessel (Type u)] [Vessel Sample.{u}] : List Reaction :=
  [stock (Type u), stock Sample.{u},
   prepared (fun t : Sample.{u} => t.1),
   prepared (@Prod.{u,u}), prepared (fun A B : Type u => (A → B)),
   prepared (@List.{u}), prepared (@combine.{u}), prepared (@constant.{u}),
   prepared (@seriesOf.{u}), prepared (@pushInto.{u}), prepared (@applyAt.{u})]

def climb.{u} [Vessel (Type u)] [Vessel Sample.{u}]
    [Vessel (Type (u+1))] [Vessel Sample.{u+1}] : List Reaction :=
  [prepared (@caseUp.{u}), prepared (@labelUp.{u}),
   prepared (Type u),prepared Sample.{u}]

def exchange.{u,v} [Vessel (Type u)] [Vessel Sample.{u}]
    [Vessel (Type (max u v))] [Vessel Sample.{max u v}] : List Reaction :=
  [prepared (@takeUp.{u,v}), prepared (@spaceUp.{u,v})]

def strata : List (List Reaction) :=
  [layer.{0},
    climb.{0},
    exchange.{0,0},
    exchange.{0,1},
    exchange.{0,2},
    exchange.{0,3},
    exchange.{0,4},
    exchange.{0,5},
    exchange.{0,6},
    exchange.{0,7},
    layer.{1},
    climb.{1},
    exchange.{1,1},
    exchange.{1,2},
    exchange.{1,3},
    exchange.{1,4},
    exchange.{1,5},
    exchange.{1,6},
    exchange.{1,7},
    layer.{2},
    climb.{2},
    exchange.{2,2},
    exchange.{2,3},
    exchange.{2,4},
    exchange.{2,5},
    exchange.{2,6},
    exchange.{2,7},
    layer.{3},
    climb.{3},
    exchange.{3,3},
    exchange.{3,4},
    exchange.{3,5},
    exchange.{3,6},
    exchange.{3,7},
    layer.{4},
    climb.{4},
    exchange.{4,4},
    exchange.{4,5},
    exchange.{4,6},
    exchange.{4,7},
    layer.{5},
    climb.{5},
    exchange.{5,5},
    exchange.{5,6},
    exchange.{5,7},
    layer.{6},
    climb.{6},
    exchange.{6,6},
    exchange.{6,7},
    layer.{7},
    exchange.{7,7}]

end
end Fusion

/- FusionChemistry.lean -/
/-! The medium is fixed before measuring any population. Each
channel contributes a product for every ordered encounter. -/

namespace Fusion
open Classical
noncomputable section

def repeatAt (f : Nat → Dot → Dot) (a : Dot) : Nat → Dot
  | 0 => a
  | i+1 => f i (repeatAt f a i)

def cycle : Reaction := fun a b s =>
  match a s with
  | .pair d i => ifPoint (Ground Nat) i fun n =>
      repeatAt (fun k x => b (x :: natural k :: s)) d n.down
  | _ => .blank

def onSpace (f : (A : Type 8) → Dot) : Reaction := touch fun
  | .space A => f A
  | _ => .blank
def onPair (f : (A B : Type 8) → Dot) : Reaction := cross fun
  | .space A, .space B => f A B
  | _, _ => .blank

def chainsKit : List Reaction :=
  [onSpace fun A => .point (fun l : List A => ULift.up.{8} l.length),
   onSpace fun A => .point (fun l r : List A => l ++ r),
   onSpace fun A => .point (fun x (l : List A) => ULift.up.{8} (x ∈ l)),
   onSpace fun A => .point (fun (l : List A) (i : Ground Nat) (x : A) =>
       (l[i.down]?).getD x),
   onSpace fun A => .point (fun (p : A → Ground Prop) (l : List A) =>
       l.filter (fun x => decide (p x).down)),
   onPair fun A B => .point (fun f => @List.map A B f),
   onPair fun A B => .point (fun f => @List.flatMap A B f)]

def arithmetic : List Reaction :=
  [prepared Nat.add, prepared Nat.sub, prepared Nat.mul, prepared Nat.div,
   prepared Nat.mod, prepared Nat.pow, prepared (min : Nat → Nat → Nat),
   prepared (max : Nat → Nat → Nat),
   prepared (fun a b : Nat => a ≤ b), prepared (fun a b : Nat => a < b),
   prepared List.range, prepared (fun p : Prop => decide p),
   stock Bool, prepared false, prepared true]

def pureSamples : List Reaction :=
  [prepared (vial ()), prepared (vial false), prepared (vial true),
   prepared (vial True), prepared (vial False), prepared (@vial Nat),
   prepared (vial Prop), prepared (vial Unit), prepared (vial Bool),
   prepared (vial Nat), prepared (vial Int)]

def recipes : List (List Reaction) :=
  [basic,structures,shapes,[cycle],chainsKit,arithmetic,pureSamples] ++ strata

def medium := recipes.flatten
def amountOfMatter := volume medium

end
end Fusion

/- ColorCoagulation.lean -/
namespace TreeColors

/-- The output of two successive population experiments. -/
noncomputable def hundredFifthEntry : Nat := Fusion.amountOfMatter

end TreeColors

#check TreeColors.hundredFifthEntry
#print axioms TreeColors.hundredFifthEntry
