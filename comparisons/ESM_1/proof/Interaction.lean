import Trees


/- TaggedData -/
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

/- FusionAtoms -/
namespace Fusion
open Classical
noncomputable section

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

/- FusionKinetics -/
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

/- FusionSpaces -/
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

/- FusionShapes -/
namespace Fusion
noncomputable section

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

/- FusionVessels -/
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

/- FusionSamples -/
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

/- FusionChemistry -/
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

/- ColorCoagulation -/
namespace TreeColors

/-- The output of two successive population experiments. -/
noncomputable def hundredFifthEntry : Nat := Fusion.amountOfMatter
end TreeColors

/- FusionDominance -/
namespace Fusion
open Classical
noncomputable section
variable {u v : Rate} {d : Medium} {n k i j : Nat} {f g : Particle}

theorem stays (a : f ∈ cloud d u v i) (h : i ≤ j) : f ∈ cloud d u v j := by
  induction h with
  | refl => exact a
  | step _ e => exact List.mem_append_left _ e

theorem collides {r : Reaction} (p : r ∈ d) (x : f ∈ cloud d u v i)
    (y : g ∈ cloud d u v j) : r f g ∈ cloud d u v (max i j+1) := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,stays x (Nat.le_max_left i j),?_⟩)
  exact List.mem_flatMap.mpr ⟨_,stays y (Nat.le_max_right i j),List.mem_map_of_mem p⟩

theorem atom_inj {A : Type 8} {a b : A} (e : Dot.point a = Dot.point b) : a = b := by
  cases e
  rfl

theorem rate_inj {f g : Rate} (h : fixed f = fixed g) : f = g := by
  funext i
  exact congrArg ULift.down (congrFun (atom_inj h) (ULift.up i))

theorem emits {a : Particle} (e : fixed f₁ = a []) (x : Nat) :
    amount a x = f₁ x := by
  have q : ∃ f, fixed f = a [] := ⟨f₁,e⟩
  rw [amount,dite_eq_left q,rate_inj ((choose_spec q).trans e.symm)]

theorem in_sum {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | p
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih p) (Nat.le_add_left _ _)

theorem component (h : f ∈ cloud d u v i) (b : i ≤ n) {z : Rate}
    (e : fixed z = f []) : 2 ^ (n+z n) < joint d u v n := by
  have t : z n ≤ yieldAt (cloud d u v n) n := by
    rw [← emits e n]
    exact in_sum (List.mem_map_of_mem (f:=fun p => amount p n) (stays h b))
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

theorem splitAt (d : Medium) (i j n) :
    joint d (population d i) (population d j) n ≤ population d (i+j+1) n := by
  rw [population]
  unfold collect
  refine in_sum (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩)
  simp only [dite_eq_left (show i ≤ i+j by omega),Nat.add_sub_cancel_left]

theorem alwaysLeft (d : Medium) (u v : Rate) (n) : 2 ^ (n+u n) < joint d u v n :=
  component (i:=0) (f:=one (fixed u)) List.mem_cons_self (Nat.zero_le _) rfl

theorem next (d : Medium) (i n) :
    2^(n+population d i n) < population d (i+1) n :=
  Nat.lt_of_lt_of_le (alwaysLeft _ _ _ _) (splitAt d i 0 n)

theorem step (d : Medium) (i n) : population d i n < population d (i+1) n :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self) (next d i n)

theorem older (a : i ≤ j) (n : Nat) : population d i n ≤ population d j n := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ t => exact Nat.le_trans t (Nat.le_of_lt (step _ _ _))

theorem starting (d : Medium) (i n) : n < population d i n := by
  have e : n < population d 0 n := by rw [population]; exact Nat.lt_succ_self _
  exact Nat.lt_of_lt_of_le e (older (Nat.zero_le _) _)

theorem initialRoom : 2^256 ≤ patterns medium := by
  have a : 16 ≤ medium.length := by
    unfold medium recipes
    rw [List.cons_append,List.flatten_cons,List.length_append]
    exact Nat.le_add_right basic.length _
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul a a)
end
end Fusion

/- FusionExposure -/
namespace Fusion
open Classical
noncomputable section
universe i u v

structure Lab (I : Type i) where
  left : Rate
  right : Rate
  feed : I → Samples

def openLab (a b : Rate) : Lab Samples := ⟨a,b,id⟩

def push {I : Type i} (s : Lab I) (A : Type u) [Vessel A] : Lab (I × A) :=
  ⟨s.left,s.right,fun j => jar j.2 :: s.feed j.1⟩

def Seen {I : Type i} (s : Lab I) (b : I → Dot) (n : Nat) :=
  ∃ f ∈ cloud medium s.left s.right n, ∀ i, f (s.feed i) = b i

def Hit {I : Type i} (s : Lab I) {A : Type u} [Vessel A] (f : I → A) (n : Nat) :=
  Seen s (fun i => jar (f i)) n

def Source {A : Type u} [Vessel A] (x : A) (n : Nat) :=
  ∀ a b, Hit (openLab a b) (fun _ => x) n

def Domain (A : Type u) [Vessel A] (n : Nat) :=
  ∀ a b, Seen (openLab a b) (fun _ => name A) n
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v}
  [Vessel A] [Vessel B] {x : I → Dot} {y : I → Dot} {k m n : Nat}

theorem useKit {l : List Reaction} (h : l ∈ recipes) {r : Reaction} (v : r ∈ l) : r ∈ medium :=
  List.mem_flatten.mpr ⟨l,h,v⟩

theorem labLeft (s : Lab I) : Hit s (fun _ => s.left) 0 :=
  ⟨one (fixed s.left),List.mem_cons_self,fun _ => rfl⟩

theorem Seen.weaken (p : Seen s x k) (h : k ≤ n) : Seen s x n :=
  let ⟨_,b,a⟩ := p
  ⟨_,stays b h,a⟩

theorem Hit.weaken {f : I → A} (p : Hit s f k) (h : k ≤ n) : Hit s f n :=
  Seen.weaken p h

theorem Source.weaken {v : A} (p : Source v k) (h : k ≤ n) : Source v n :=
  fun a b => (p a b).weaken h

theorem Domain.weaken (p : Domain A k) (h : k ≤ n) : Domain A n :=
  fun a b => (p a b).weaken h

theorem Seen.change (p : Seen s x k) (h : ∀ i, x i = y i) : Seen s y k :=
  (funext h) ▸ p

theorem repack {f : I → A} {g : I → B} (p : Hit s f k) (h : ∀ i, jar (f i) = jar (g i)) :
    Hit s g k := Seen.change p h

theorem Hit.eqn {f g : I → A} (p : Hit s f k) (h : ∀ i, f i = g i) : Hit s g k :=
  (funext h) ▸ p

theorem Source.use {v : A} (p : Source v k) (s : Lab I) : Hit s (fun _ => v) k :=
  let ⟨_,b,a⟩ := p s.left s.right
  ⟨_,b,fun i => a (s.feed i)⟩

theorem Domain.use (p : Domain A k) (s : Lab I) : Seen s (fun _ => name A) k :=
  let ⟨_,b,a⟩ := p s.left s.right
  ⟨_,b,fun i => a (s.feed i)⟩

theorem emitted {d : Dot} (s : Lab I) (h : emit d ∈ medium) :
    Seen s (fun _ => d) 1 := by
  obtain ⟨u,g,_⟩ := labLeft s
  exact ⟨_,collides h g g,fun _ => rfl⟩

theorem supplied {a : A} (h : prepared a ∈ medium) : Source a 1 :=
  fun _ _ => emitted _ h

theorem stocked (h : stock A ∈ medium) : Domain A 1 :=
  fun _ _ => emitted _ h

theorem Seen.join (p : Seen s x k) (q : Seen s y m) {w : Dot → Dot → Dot}
    (h : cross w ∈ medium) : Seen s (fun i => w (x i) (y i)) (max k m + 1) := by
  obtain ⟨f,hf,a⟩ := p
  obtain ⟨g,hg,b⟩ := q
  exact ⟨_,collides h hf hg,fun i => congr (congrArg w (a i)) (b i)⟩

theorem Seen.turn (p : Seen s x k) {w : Dot → Dot} (h : touch w ∈ medium) :
    Seen s (fun i => w (x i)) (k+1) := by
  obtain ⟨f,hf,a⟩ := p
  have t := collides h hf hf
  rw [Nat.max_self] at t
  exact ⟨_,t,fun i => congrArg w (a i)⟩

theorem Hit.paid {f : Rate} {a b : Rate} (h : Hit (openLab a b) (fun _ => f) k)
    (e : k ≤ n) : 2 ^ (n+f n) < joint medium a b n :=
  let ⟨_,r,g⟩ := h
  component r e (g []).symm
end
end Fusion

/- FusionIngredients -/
namespace Fusion
open Classical
noncomputable section

theorem base0 : basic ∈ recipes := List.mem_cons_self

theorem in0_0 : first ∈ medium :=
  useKit base0 (List.mem_cons_self)

theorem in0_1 : shift ∈ medium :=
  useKit base0 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_2 : cross Dot.pair ∈ medium :=
  useKit base0 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_3 : cross arrows ∈ medium :=
  useKit base0 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_4 : cross evaluate ∈ medium :=
  useKit base0 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_5 : bind ∈ medium :=
  useKit base0 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_6 : stock Nat ∈ medium :=
  useKit base0 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_7 : stock Prop ∈ medium :=
  useKit base0 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_8 : prepared 0 ∈ medium :=
  useKit base0 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_9 : prepared Nat.succ ∈ medium :=
  useKit base0 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_10 : prepared True ∈ medium :=
  useKit base0 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_11 : touch inverseTest ∈ medium :=
  useKit base0 (by (iterate 11 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_12 : cross same ∈ medium :=
  useKit base0 (by (iterate 12 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_13 : cross decideAt ∈ medium :=
  useKit base0 (by (iterate 13 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_14 : every ∈ medium :=
  useKit base0 (by (iterate 14 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in0_15 : singleton ∈ medium :=
  useKit base0 (by (iterate 15 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base1 : structures ∈ recipes := by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self

theorem in1_0 : cross pairSpace ∈ medium :=
  useKit base1 (List.mem_cons_self)

theorem in1_1 : cross pairPoint ∈ medium :=
  useKit base1 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_2 : cross (splitPoint true) ∈ medium :=
  useKit base1 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_3 : cross (splitPoint false) ∈ medium :=
  useKit base1 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_4 : touch chainSpace ∈ medium :=
  useKit base1 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_5 : touch empty ∈ medium :=
  useKit base1 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_6 : cross insert ∈ medium :=
  useKit base1 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_7 : cross cut ∈ medium :=
  useKit base1 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_8 : cross select ∈ medium :=
  useKit base1 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_9 : cross forget ∈ medium :=
  useKit base1 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_10 : series ∈ medium :=
  useKit base1 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in1_12 : inspect ∈ medium :=
  useKit base1 (by (iterate 12 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base2 : shapes ∈ recipes := by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self

theorem in2_0 : stock Empty ∈ medium :=
  useKit base2 (List.mem_cons_self)

theorem in2_1 : stock Unit ∈ medium :=
  useKit base2 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_2 : prepared () ∈ medium :=
  useKit base2 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_3 : cross alternative ∈ medium :=
  useKit base2 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_4 : cross leftIn ∈ medium :=
  useKit base2 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_5 : cross rightIn ∈ medium :=
  useKit base2 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_6 : touch (withFour fun A B C D => .space (Shape A B C D)) ∈ medium :=
  useKit base2 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_7 : touch (withFour fun A B C D => .point (@Shape.atom A B C D)) ∈ medium :=
  useKit base2 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_8 : touch (withFour fun A B C D => .point (@Shape.pendant A B C D)) ∈ medium :=
  useKit base2 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_9 : touch (withFour fun A B C D => .point (@Shape.bridge A B C D)) ∈ medium :=
  useKit base2 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in2_10 : touch (withFour fun A B C D => .point (fun w (f : Ground Nat → Shape A B C D) => Shape.spray w fun i => f (.up i))) ∈ medium :=
  useKit base2 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base3 : [cycle] ∈ recipes := by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self

theorem in3_0 : cycle ∈ medium :=
  useKit base3 (List.mem_cons_self)

theorem base4 : chainsKit ∈ recipes := by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self

theorem in4_0 : (onSpace fun A => .point (fun l : List A => ULift.up.{8} l.length)) ∈ medium :=
  useKit base4 (List.mem_cons_self)

theorem in4_1 : (onSpace fun A => .point (fun l r : List A => l ++ r)) ∈ medium :=
  useKit base4 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in4_2 : (onSpace fun A => .point (fun x (l : List A) => ULift.up.{8} (x ∈ l))) ∈ medium :=
  useKit base4 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in4_3 : (onSpace fun A => .point (fun (l : List A) (i : Ground Nat) (x : A) =>
       (l[i.down]?).getD x)) ∈ medium :=
  useKit base4 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in4_4 : (onSpace fun A => .point (fun (p : A → Ground Prop) (l : List A) =>
       l.filter (fun x => decide (p x).down))) ∈ medium :=
  useKit base4 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in4_5 : (onPair fun A B => .point (fun f => @List.map A B f)) ∈ medium :=
  useKit base4 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in4_6 : (onPair fun A B => .point (fun f => @List.flatMap A B f)) ∈ medium :=
  useKit base4 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base5 : arithmetic ∈ recipes := by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self

theorem in5_0 : prepared Nat.add ∈ medium :=
  useKit base5 (List.mem_cons_self)

theorem in5_1 : prepared Nat.sub ∈ medium :=
  useKit base5 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in5_2 : prepared Nat.mul ∈ medium :=
  useKit base5 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in5_3 : prepared Nat.div ∈ medium :=
  useKit base5 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in5_4 : prepared Nat.mod ∈ medium :=
  useKit base5 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in5_5 : prepared Nat.pow ∈ medium :=
  useKit base5 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in5_6 : prepared (min : Nat → Nat → Nat) ∈ medium :=
  useKit base5 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in5_7 : prepared (max : Nat → Nat → Nat) ∈ medium :=
  useKit base5 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in5_10 : prepared List.range ∈ medium :=
  useKit base5 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem base6 : pureSamples ∈ recipes := by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self

theorem in6_0 : prepared (vial ()) ∈ medium :=
  useKit base6 (List.mem_cons_self)

theorem in6_1 : prepared (vial false) ∈ medium :=
  useKit base6 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_2 : prepared (vial true) ∈ medium :=
  useKit base6 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_3 : prepared (vial True) ∈ medium :=
  useKit base6 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_4 : prepared (vial False) ∈ medium :=
  useKit base6 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_5 : prepared (@vial Nat) ∈ medium :=
  useKit base6 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_6 : prepared (vial Prop) ∈ medium :=
  useKit base6 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_7 : prepared (vial Unit) ∈ medium :=
  useKit base6 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_8 : prepared (vial Bool) ∈ medium :=
  useKit base6 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_9 : prepared (vial Nat) ∈ medium :=
  useKit base6 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)

theorem in6_10 : prepared (vial Int) ∈ medium :=
  useKit base6 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)
end
end Fusion

/- FusionBinding -/
namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

theorem put_back (x : A) : get A (put x) = x := Vessel.back _

theorem put_forth (x : Bin A) : put (get A x) = x := Vessel.forth _

theorem jar_inj {x y : A} (h : jar x = jar y) : x = y := by
  have a := congrArg (get A) (atom_inj h)
  simpa only [put_back] using a

theorem ifHere {X : Type 8} (x : X) (f : X → Dot) : ifPoint X (.point x) f = f x := by
  have h : ∃ a : X, Dot.point a = Dot.point x := ⟨x,rfl⟩
  rw [ifPoint,dite_eq_left h,atom_inj (choose_spec h)]

theorem ifBuilt {X Y : Type 8} (f : X → Y) {g : X → Dot}
    (a : ∀ x, g x = .point (f x)) : ifMap X Y g = .point f := by
  have h : ∃ f : X → Y, ∀ x, Dot.point (f x) = g x := ⟨f,fun x => (a x).symm⟩
  rw [ifMap,dite_eq_left h]
  exact congrArg (@Dot.point (X → Y)) (funext fun x => atom_inj ((choose_spec h x).trans (a x)))

theorem Domain.num : Domain Nat 1 := stocked in0_6

theorem Domain.logic : Domain Prop 1 := stocked in0_7

theorem Domain.nil : Domain Empty 1 := stocked in2_0

theorem Domain.unit : Domain Unit 1 := stocked in2_1

theorem Domain.fn (a : Domain A n) (b : Domain B m) : Domain (A → B) (max n m+1) :=
  fun u v => (a u v).join (b u v) in0_3

theorem Domain.prod (a : Domain A n) (b : Domain B m) : Domain (A × B) (max n m+1) :=
  fun u v => (a u v).join (b u v) in1_0

theorem Domain.sum (a : Domain A n) (b : Domain B m) : Domain (A ⊕ B) (max n m+1) :=
  fun u v => (a u v).join (b u v) in2_3

theorem Domain.list (a : Domain A n) : Domain (List A) (n+1) :=
  fun u v => (a u v).turn in1_4

theorem here (s : Lab I) (A : Type u) [Vessel A] : Hit (push s A) (fun x => x.2) 1 := by
  obtain ⟨f,h,_⟩ := labLeft (push s A)
  exact ⟨_,collides in0_0 h h,fun _ => rfl⟩

theorem Seen.under {v : I → Dot} (t : Seen s v n) (B : Type u) [Vessel B] :
    Seen (push s B) (fun i => v i.1) (n+1) := by
  obtain ⟨f,h,a⟩ := t
  have q := collides in0_1 h h
  rw [Nat.max_self] at q
  exact ⟨_,q,fun i => a i.1⟩

theorem Hit.under {v : I → A} (t : Hit s v n) (B : Type v) [Vessel B] :
    Hit (push s B) (fun i => v i.1) (n+1) := Seen.under t _

theorem application (f : A → B) (x : A) :
    evaluate (.pair (name B) (jar f)) (jar x) = jar (f x) := by
  change ifPoint (Bin A → Bin B) (.point (fun a => put (f (get A a))))
    (fun g => .point (g (put x))) = _
  rw [ifHere]
  dsimp only
  rw [put_back]
  rfl

theorem Hit.ap {f : I → A → B} {x : I → A}
    (p : Hit s f n) (q : Hit s x m) (b : Domain B k) :
    Hit s (fun i => f i (x i)) (max (max k n+1) m + 1) :=
  Seen.change (((b.use s).join p in0_2).join q in0_4) fun i => application (f i) (x i)

theorem Source.ap {f : A → B} {x : A}
    (p : Source f n) (q : Source x m) (b : Domain B k) :
    Source (f x) (max (max k n+1) m + 1) :=
  fun u v => (p u v).ap (q u v) b

theorem Domain.lam (a : Domain A k) (b : Domain B m)
    {f : I × A → B} (p : Hit (push s A) f n) :
    Hit s (fun i x => f (i,x)) (max (max k m + 1) n+1) := by
  obtain ⟨w,h,d⟩ := (a.use s).join (b.use s) in0_2
  obtain ⟨v,j,c⟩ := p
  refine ⟨_,collides in0_5 h j,?_⟩
  intro i
  rw [bind,d]
  change ifMap (Bin A) (Bin B) (fun x => v (.point x :: s.feed i)) =
    .point (fun x => put (f (i,get A x)))
  apply ifBuilt
  intro x
  have y := c (i,get A x)
  change v (.point (put (get A x)) :: s.feed i) = jar (f (i,get A x)) at y
  rw [put_forth] at y
  exact y
end
end Fusion

/- FusionLogic -/
namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}
variable {p q : I → Prop} {x y : I → A}

theorem compare (x y : A) : same (jar x) (jar y) = jar (x=y) := by
  change truth (jar x = jar y) = truth _
  exact congrArg truth (propext ⟨jar_inj,congrArg jar⟩)

theorem Hit.test (a : Hit s x n) (b : Hit s y m) :
    Hit s (fun i => x i = y i) (max n m+1) :=
  Seen.change (Seen.join a b in0_12) fun i => compare (x i) (y i)

theorem logical (p : Prop) : jar p = truth True ↔ p :=
  ⟨fun h => of_eq_true (jar_inj (y:=True) h),fun h => congrArg jar (eq_true h)⟩

theorem Hit.neg (a : Hit s p n) : Hit s (fun i => ¬p i) (n+1) :=
  Seen.change (Seen.turn a in0_11) fun i => congrArg truth (propext (not_congr (logical (p i))))

theorem choiceTest (p : Prop) [Decidable p] (u v : A) :
    decideAt (jar p) (.pair (jar u) (jar v)) = jar (if p then u else v) := by
  rw [decideAt]
  split
  · next h => rw [ite_eq_left ((logical _).mp h)]
  · next h => rw [ite_eq_right (mt (logical _).mpr h)]

theorem Hit.choose (a : Hit s p n) (b : Hit s x m) (c : Hit s y k)
    [e : ∀ i, Decidable (p i)] :
    Hit s (fun i => if p i then x i else y i) (max n (max m k+1)+1) :=
  Seen.change (Seen.join a (Seen.join b c in0_2) in0_13)
    (fun i => choiceTest (p i) (x i) (y i))

theorem Hit.yes (s : Lab I) : Hit s (fun _ => True) 1 := (supplied in0_10).use s

theorem Hit.no (s : Lab I) : Hit s (fun _ => False) 2 :=
  (Hit.yes s).neg.eqn fun _ => propext ⟨fun h => h trivial,False.elim⟩

theorem Hit.both (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i ∧ q i) (max n (max m 2+1)+1) := by
  refine (a.choose b (Hit.no s)).eqn ?_
  intro i
  by_cases h : p i <;> simp [h]

theorem Hit.either (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i ∨ q i) (max n (max 1 m+1)+1) := by
  refine (a.choose (Hit.yes s) b).eqn ?_
  intro i
  by_cases h : p i <;> simp [h]

theorem Hit.imp (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i → q i) (max n (max m 1+1)+1) := by
  refine (a.choose b (Hit.yes s)).eqn ?_
  intro i
  by_cases h : p i <;> simp [h]

theorem Hit.iff (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i ↔ q i) (max n m+1) :=
  (a.test b).eqn fun _ => propext ⟨fun h => iff_of_eq h,propext⟩

theorem reacts {b : I × A → Prop} {v : Particle}
    (h : ∀ i, v ((push s A).feed i) = jar (b i)) (i : I) (x : Bin A) :
    v (Dot.point x :: s.feed i) = truth True ↔ b (i,get A x) := by
  have y := h (i,get A x)
  change v (Dot.point (put (get A x)) :: s.feed i) = jar (b (i,get A x)) at y
  rw [put_forth] at y
  rw [y,logical]

theorem Domain.all (a : Domain A k) {b : I × A → Prop} (h : Hit (push s A) b n) :
    Hit s (fun i => ∀ x, b (i,x)) (max k n+1) := by
  obtain ⟨w,r,d⟩ := a.use s
  obtain ⟨v,t,c⟩ := h
  refine ⟨_,collides in0_14 r t,?_⟩
  intro i
  rw [every,d]
  apply congrArg truth
  apply propext
  refine ⟨fun f x => ?_,fun g x => (reacts c i x).mpr (g _)⟩
  have e := (reacts c i _).mp (f (put x))
  rwa [put_back] at e

theorem Domain.some (a : Domain A k) {b : I × A → Prop} (h : Hit (push s A) b n) :
    Hit s (fun i => ∃ x, b (i,x)) (max k (n+1)+1+1) :=
  (a.all h.neg).neg.eqn (fun _ => propext (Classical.not_forall_not))

theorem Domain.solve (a : Domain A k) {b : I × A → Prop} (h : Hit (push s A) b n)
    {out : I → A} (spec : ∀ i x, b (i,x) ↔ x = out i) :
    Hit s out (max k n+1) := by
  obtain ⟨w,r,d⟩ := a.use s
  obtain ⟨v,t,c⟩ := h
  refine ⟨_,collides in0_15 r t,?_⟩
  intro i
  rw [singleton,d]
  have e : ∃ x : Bin A, v (Dot.point x :: s.feed i) = truth True :=
    ⟨put (out i),(reacts c i _).mpr ((spec _ _).mpr (put_back _))⟩
  change (if h : ∃ x : Bin A, v (Dot.point x :: s.feed i) = truth True
    then Dot.point (Classical.choose h) else .blank) = _
  rw [dite_eq_left e]
  have l := (spec _ _).mp ((reacts c i _).mp (choose_spec e))
  exact congrArg (@Dot.point (Bin A)) ((put_forth _).symm.trans (congrArg put l))
end
end Fusion

/- FusionPairs -/
namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

theorem Hit.pair {x : I → A} {y : I → B} (p : Hit s x n) (q : Hit s y k) :
    Hit s (fun i => (x i,y i)) (max n k+1) :=
  Seen.join p q in1_1

theorem Hit.fst {x : I → A × B} (p : Hit s x n) (a : Domain A k) (b : Domain B m) :
    Hit s (fun i => (x i).1) (max (max k m+1) n+1) := by
  refine Seen.change (((a.use s).join (b.use s) in0_2).join p in1_2) ?_
  intro i
  change ifPoint (Bin A × Bin B) (.point (put (x i).1,put (x i).2))
    (fun t => Dot.point t.1) = _
  rw [ifHere]
  rfl

theorem Hit.snd {x : I → A × B} (p : Hit s x n) (a : Domain A k) (b : Domain B m) :
    Hit s (fun i => (x i).2) (max (max k m+1) n+1) := by
  refine Seen.change (((a.use s).join (b.use s) in0_2).join p in1_3) ?_
  intro i
  change ifPoint (Bin A × Bin B) (.point (put (x i).1,put (x i).2))
    (fun t => Dot.point t.2) = _
  rw [ifHere]
  rfl

theorem Hit.inl {x : I → A} (p : Hit s x n) (b : Domain B k) :
    Hit s (fun i => Sum.inl (x i) : I → A ⊕ B) (max n k+1) :=
  Seen.join p (b.use s) in2_4

theorem Hit.inr {x : I → B} (p : Hit s x n) (a : Domain A k) :
    Hit s (fun i => Sum.inr (x i) : I → A ⊕ B) (max k n+1) :=
  Seen.join (a.use s) p in2_5

theorem Domain.emptyList (a : Domain A k) : Source ([] : List A) (k+1) :=
  fun u v => (a u v).turn in1_5

theorem Hit.cons {x : I → A} {y : I → List A} (p : Hit s x n) (q : Hit s y k) :
    Hit s (fun i => x i :: y i) (max n k+1) := by
  refine Seen.change (Seen.join p q in1_6) ?_
  intro i
  change ifPoint (List (Bin A)) (.point ((y i).map put)) (fun l => Dot.point (put (x i) :: l)) = _
  rw [ifHere]
  rfl
variable {pred : A → Prop}

theorem Domain.subtype (a : Domain A k) (h : Source pred n) :
    Domain (Subtype pred) (max k n+1) := by
  intro u v
  refine Seen.change ((a u v).join (h u v) in1_7) ?_
  intro _
  change ifPoint (Bin A → Ground Prop) (.point (put pred : Bin A → Ground Prop))
    (fun b => .space {x // (b x).down}) = _
  rw [ifHere]
  rfl

theorem Hit.val {x : I → Subtype pred} (g : Hit s x m) (a : Domain A k) (h : Source pred n) :
    Hit s (fun i => (x i).val) (max (max k n+1) m+1) := by
  refine Seen.change (((a.use s).join (h.use s) in0_2).join g in1_9) ?_
  intro i
  change ifPoint (Bin A → Ground Prop) (.point (put pred : Bin A → Ground Prop))
    (fun b => ifPoint {x // (b x).down} _ (fun z => .point z.val)) = _
  rw [ifHere]
  exact ifHere (put (x i)) (fun z => .point z.val)

theorem Hit.wrap {x : I → Subtype pred} (g : Hit s (fun i => (x i).val) m)
    (h : Source pred n) : Hit s x (max n m+1) := by
  refine Seen.change (Seen.join (h.use s) g in1_8) ?_
  intro i
  change ifPoint (Bin A → Ground Prop) (.point (put pred : Bin A → Ground Prop))
    (fun b => if e : (b (put (x i).val)).down then
      .point (⟨put (x i).val,e⟩ : {y // (b y).down}) else .blank) = _
  rw [ifHere]
  have r : pred (get A (put (x i).val)) := by rw [put_back];exact (x i).property
  change (put pred (put (x i).val)).down at r
  rw [dite_eq_left r]
  rfl
end
end Fusion

/- FusionChains -/
namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

theorem Domain.singleOp (a : Domain A k) (c : (X : Type 8) → Dot)
    (h : onSpace c ∈ medium) (x : B) (e : c (Bin A) = jar x) :
    Source x (k+1) :=
  fun u v => ((a u v).turn h).change (fun _ => e)

theorem Domain.twoOp (a : Domain A k) (b : Domain B m) (c : (X Y : Type 8) → Dot)
    (h : onPair c ∈ medium) (x : C) (e : c (Bin A) (Bin B) = jar x) :
    Source x (max k m+1) :=
  fun u v => ((a u v).join (b u v) h).change (fun _ => e)

theorem lengthCode (a : List (Bin A)) : (a.map (get A)).length = a.length :=
  List.length_map _

theorem putMap (a : List (Bin A)) : (a.map (get A)).map put = a := by
  exact @Vessel.forth (List A) _ a

theorem putFn (f : Bin A → Bin B) (z : Bin A) : put (get (A → B) f (get A z)) = f z := by
  change put (get B (f (put (get A z)))) = _
  rw [put_forth,put_forth]

theorem Domain.len (a : Domain A k) : Source (@List.length A) (k+1) := by
  refine a.singleOp _ in4_0 _ ?_
  apply congrArg (@Dot.point (List (Bin A) → Ground Nat))
  funext l
  exact congrArg ULift.up (lengthCode l).symm

theorem Domain.append (a : Domain A k) :
    Source (fun l r : List A => l ++ r) (k+1) := by
  refine a.singleOp _ in4_1 _ ?_
  apply congrArg (@Dot.point (List (Bin A) → List (Bin A) → List (Bin A)))
  funext l r
  change l ++ r = ((l.map (get A)) ++ r.map (get A)).map put
  rw [List.map_append,putMap,putMap]

theorem Domain.mem (a : Domain A k) :
    Source (fun x (l : List A) => x ∈ l) (k+1) := by
  refine a.singleOp _ in4_2 _ ?_
  apply congrArg (@Dot.point (Bin A → List (Bin A) → Ground Prop))
  funext x l
  apply congrArg ULift.up
  change (x ∈ l) = (get A x ∈ l.map (get A))
  apply propext
  refine ⟨fun h => List.mem_map_of_mem h,?_⟩
  intro h
  obtain ⟨y,q,e⟩ := List.mem_map.mp h
  have t := congrArg put e
  rw [put_forth,put_forth] at t
  rwa [← t]

theorem Domain.atD (a : Domain A k) :
    Source (fun (l : List A) (i : Nat) x => l[i]?.getD x) (k+1) := by
  refine a.singleOp _ in4_3 _ ?_
  apply congrArg (@Dot.point (List (Bin A) → Ground Nat → Bin A → Bin A))
  funext l i x
  change l[i.down]?.getD x = put ((l.map (get A))[i.down]?.getD (get A x))
  rw [List.getElem?_map]
  cases l[i.down]? <;> exact (put_forth _).symm

theorem Domain.filter (a : Domain A k) :
    Source (fun (p : A → Prop) (l : List A) => l.filter (fun x => decide (p x))) (k+1) := by
  refine a.singleOp _ in4_4 _ ?_
  apply congrArg (@Dot.point ((Bin A → Ground Prop) → List (Bin A) → List (Bin A)))
  funext p l
  change (l.filter fun x => decide (p x).down) =
    ((l.map (get A)).filter fun x => decide (p (put x)).down).map put
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.filter_cons,put_forth]
    split <;> simp only [List.map_cons,put_forth,ih]

theorem Domain.map (a : Domain A k) (b : Domain B m) :
    Source (fun f => @List.map A B f) (max k m+1) := by
  refine a.twoOp b _ in4_5 _ ?_
  apply congrArg (@Dot.point ((Bin A → Bin B) → List (Bin A) → List (Bin B)))
  funext f l
  change l.map f = ((l.map (get A)).map (get (A → B) f)).map put
  simp only [List.map_map,Function.comp_def,putFn]

theorem Domain.flatMap (a : Domain A k) (b : Domain B m) :
    Source (fun f => @List.flatMap A B f) (max k m+1) := by
  refine a.twoOp b _ in4_6 _ ?_
  apply congrArg (@Dot.point ((Bin A → List (Bin B)) → List (Bin A) → List (Bin B)))
  funext f l
  change l.flatMap f = ((l.map (get A)).flatMap (get (A → List B) f)).map put
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append]
    rw [← ih]
    exact congrArg (· ++ l.flatMap f)
      (putFn (B:=List B) f x).symm
end
end Fusion

/- FusionIteration -/
namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

def AtStep (s : Lab I) (a : I → Nat → Dot) (k : Nat) :=
  ∃ p ∈ cloud medium s.left s.right k,
    ∀ i j, p (a i j :: natural j :: s.feed i) = a i (j+1)

theorem loop {a : I → Nat → Dot} {x : I → Nat}
    (f : Seen s (fun i => a i 0) n) (step : AtStep s a k) (q : Hit s x m) :
    Seen s (fun i => a i (x i)) (max (max n m+1) k+1) := by
  obtain ⟨w,r,d⟩ := f.join q in0_2
  obtain ⟨p,t,b⟩ := step
  refine ⟨_,collides in3_0 r t,?_⟩
  intro i
  rw [cycle,d]
  change ifPoint (Ground Nat) (.point (ULift.up (x i))) _ = _
  rw [ifHere]
  change repeatAt (fun j v => p (v :: natural j :: s.feed i)) (a i 0) (x i) = _
  suffices h : ∀ l, repeatAt (fun j v => p (v :: natural j :: s.feed i)) (a i 0) l = a i l from h _
  intro l
  induction l with
  | zero => rfl
  | succ l ih => rw [repeatAt,ih,b]

theorem Hit.bySteps {x : I → Nat} {v : I → A} {t : (I × Nat) × A → A}
    (q : Hit s x m) (y : Hit s v n)
    (g : Hit (push (push s Nat) A) t k)
    (f : I → Nat → A) (base : ∀ i, f i 0 = v i)
    (step : ∀ i j, f i (j+1) = t ((i,j), f i j)) :
    Hit s (fun i => f i (x i)) (max (max n m+1) k+1) := by
  refine loop (a:=fun i j => jar (f i j)) (y.eqn (fun i => (base i).symm)) ?_ q
  obtain ⟨p,h,b⟩ := g
  refine ⟨p,h,fun i j => ?_⟩
  dsimp only
  rw [step]
  exact b ((i,j),f i j)

theorem Hit.advance {x : I → Nat} (q : Hit s x m) :
    Hit s (fun i => x i+1) (max 2 m+1) :=
  ((supplied in0_9).use s).ap q Domain.num

theorem number (n : Nat) : Source n (2*n+1) := by
  induction n with
  | zero => exact supplied in0_8
  | succ n ih =>
    intro a b
    exact (ih a b).advance.weaken (by omega)

theorem Hit.iterate {x : I → Nat} {v : I → A} {t : I → Nat → A → A}
    (q : Hit s x m) (y : Hit s v n)
    (g : Hit s t k) (z : Domain A j)
    (f : I → Nat → A) (base : ∀ i, f i 0 = v i)
    (step : ∀ i r, f i (r+1) = t i r (f i r)) :
    Hit s (fun i => f i (x i)) (k+j+n+m+10) := by
  have v₀ := (g.under Nat).ap (here s Nat) (z.fn z)
  have v₁ := (v₀.under A).ap (here (push s Nat) A) z
  exact (q.bySteps y v₁ f base step).weaken (by omega)

theorem Domain.recursion (h : Domain A k) {f : Nat → A} {v : A} {g : Nat → A → A}
    (a : Source v m) (b : Source g n) (base : f 0 = v) (step : ∀ j, f (j+1) = g j (f j)) :
    Source f (n+k+m+15) := by
  intro u v'
  let s := openLab u v'
  have r := (here s Nat).iterate (a.use _) (b.use _) h (fun _ => f)
    (fun _ => base) (fun _ => step)
  exact (Domain.num.lam h r).weaken (by omega)
end
end Fusion

/- FusionTrajectory -/
namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

def scan (f : Rate) : Rate
  | 0 => 0
  | j+1 => max (scan f j) (f j)

def upper (f : Rate) (x : Nat) := scan f (x+1)

theorem scanned {f : Rate} (h : j < n) : f j ≤ scan f n := by
  induction n with
  | zero => omega
  | succ i ih =>
    rw [scan]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
    · rw [e];exact Nat.le_max_right _ _
    exact Nat.le_trans (ih l) (Nat.le_max_left _ _)

theorem Source.scan {f : Rate} (a : Source f n) : Source (Fusion.scan f) (n+32) := by
  have g : Source (fun i r : Nat => max r (f i)) (n+12) := by
    intro u v
    let s := openLab u v
    have p := Domain.num
    have t := p.fn p
    have x := ((a.use (push s Nat)).ap (here s Nat) p).under Nat
    have y := ((supplied in5_7).use _).ap (here (push s Nat) Nat) t
    exact (p.lam t (p.lam p (y.ap x p))).weaken (by omega)
  exact (Domain.num.recursion (f:=Fusion.scan f) (number 0) g rfl
    (fun _ => rfl)).weaken (by omega)

theorem Source.upper {f : Rate} (a : Source f n) : Source (Fusion.upper f) (n+40) := by
  intro u v
  have y := (here (openLab u v) Nat).advance
  exact (Domain.num.lam Domain.num ((a.scan.use _).ap y Domain.num)).weaken (by omega)

theorem Source.respond {f : Rate} (a : Source f n) (u v : Rate) :
    Hit (openLab u v) (fun _ i => Fusion.upper f (u i)) (n+48) := by
  let s := openLab u v
  have b := (labLeft (push s Nat)).ap (here s Nat) Domain.num
  exact (Domain.num.lam Domain.num ((a.upper.use _).ap b Domain.num)).weaken (by omega)

abbrev mass := population medium

/-- No monotonicity condition on f. The same collision handles every
starting point x that does not exceed the current population. -/
theorem follows {f : Rate} (a : Source f k) (q : k+48 ≤ n) (e : j ≤ mass m n) :
    2^(n+f j) < mass (m+1) n := by
  have h := (a.respond (mass m) (mass 0)).paid q
  have b : f j ≤ upper f (mass m n) := scanned (Nat.lt_succ_of_le e)
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left b n)) (Nat.lt_of_lt_of_le h (splitAt _ _ 0 _))

def stepLimit := 2^128

def available (f : Rate) := Source f stepLimit

/-- A numerical path may adapt the chosen reaction and its argument.
Its successive points are bounded by the output of the chosen reaction. -/
inductive Path (s : Nat) : Nat → Nat → Prop where
  | begin (x : Nat) (a : x ≤ s) : Path s 0 x
  | move {l x y j : Nat} {f : Rate} (p : Path s l x) (a : available f)
      (b : j ≤ x) (h : y ≤ 2^(s+f j)) : Path s (l+1) y

theorem followsPath {x} (p : Path n k x) (e : stepLimit+48 ≤ n) : x < mass k n := by
  induction p with
  | begin x a => exact Nat.lt_of_le_of_lt a (starting _ _ _)
  | move p a b h ih =>
    exact Nat.lt_of_le_of_lt h (follows a e (Nat.le_trans b (Nat.le_of_lt ih)))

theorem pathBound {x} (p : Path n k x) (e : stepLimit+48 ≤ n) (a : k ≤ n) :
    x < runAt medium n :=
  Nat.lt_of_lt_of_le (followsPath p e) (older a _)

theorem atBirth : stepLimit+48 ≤ patterns medium :=
  Nat.le_trans (by unfold stepLimit;decide) initialRoom

def scale := runAt medium (patterns medium)

theorem secondRoom : patterns medium < scale := starting _ _ _

theorem atScale : stepLimit+48 ≤ scale := Nat.le_trans atBirth (Nat.le_of_lt secondRoom)

theorem launch {x} (p : Path (patterns medium) k x) (h : k ≤ patterns medium) : x < scale :=
  pathBound p atBirth h

theorem shield {x} (p : Path scale k x) (h : k ≤ scale) : x < TreeColors.hundredFifthEntry :=
  pathBound p atScale h
end
end Fusion

/- FusionAssemblies -/
namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

def labels (A : Type u) (B : Type v) (C : Type w) (D : Type z)
    [Vessel A] [Vessel B] [Vessel C] [Vessel D] :=
  Dot.pair (.pair (name A) (name B)) (.pair (name C) (name D))

def Presented (p : Dot) (k : Nat) :=
  ∀ u v, Seen (openLab u v) (fun _ => p) k

theorem Domain.four (a : Domain A k) (b : Domain B m) (c : Domain C j) (d : Domain D n) :
    Presented (labels A B C D) (max (max k m+1) (max j n+1)+1) :=
  fun u v => ((a u v).join (b u v) in0_2).join ((c u v).join (d u v) in0_2) in0_2

theorem Presented.extract {p : Dot} (a : Presented p n) {f : Dot → Dot} (h : touch f ∈ medium)
    {x : A} (e : f p = jar x) : Source x (n+1) :=
  fun u v => ((a u v).turn h).change fun _ => e

theorem Presented.domain {p : Dot} (a : Presented p n) {f : Dot → Dot} (h : touch f ∈ medium)
    (e : f p = name A) : Domain A (n+1) :=
  fun u v => ((a u v).turn h).change fun _ => e

theorem Domain.new {Y : Type w} [Vessel Y] (a : Domain A k) (e : name A = name Y) :
    Domain Y k := fun u v => (a u v).change fun _ => e

theorem Source.relabel {x : A} {y : B} (q : Source x k) (h : jar x = jar y) :
    Source y k := fun u v => repack (q u v) fun _ => h

theorem Domain.cutoff {A : Type u} [Vessel A] {v : A} {b : A → Prop}
    (a : Domain A k) (q : Source b n)
    (e : ∀ x, b x ↔ x = v) : Source v (max k (max (max 1 n+1) 1+1)+1) :=
  fun u v => a.solve ((q.use _).ap (here (openLab u v) A) Domain.logic) fun _ => e
end
end Fusion

/- FusionBranch -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

abbrev Branch := Shape (Bin Unit) (Bin Empty) (Bin Empty) (Bin Unit)

def toBranch : Tree → Branch :=
  Tree.rec (motive := fun _ => Branch) (.atom (put ()))
    (fun _ g => .spray (put ()) g)

def ofBranch : Branch → Tree :=
  Shape.rec (motive := fun _ => Tree) (fun _ => .tip)
    (fun a _ _ => Empty.elim (get Empty a))
    (fun a _ _ _ _ => Empty.elim (get Empty a))
    (fun _ _ f => .fork f)

theorem to_of_branch (x) : toBranch (ofBranch x) = x := by
  induction x with
  | atom a => cases a; rfl
  | pendant a => exact (get Empty a).elim
  | bridge a => exact (get Empty a).elim
  | spray a f ih =>
    change Shape.spray (put ()) (fun i => toBranch (ofBranch (f i))) = _
    cases a
    exact congrArg _ (funext ih)

theorem of_to_branch (x) : ofBranch (toBranch x) = x := by
  induction x with
  | tip => rfl
  | fork f ih => exact congrArg Tree.fork (funext ih)

instance : Vessel Tree where
  carrier := Branch
  put := toBranch
  get := ofBranch
  back := of_to_branch
  forth := to_of_branch

theorem guide : Presented (labels Unit Empty Empty Unit) 3 :=
  Domain.unit.four Domain.nil Domain.nil Domain.unit

theorem tree : Domain Tree 4 := guide.domain in2_6 rfl

theorem tip : Source Tree.tip 6 := by
  have t : Source (fun _ : Unit => Tree.tip) 4 :=
    guide.extract in2_7 (by
      apply congrArg (@Dot.point (Bin Unit → Branch))
      funext a
      cases a
      rfl)
  exact (t.ap (supplied in2_2) tree).weaken (by decide)

theorem fork : Source Tree.fork 8 := by
  have a : Source (fun _ : Unit => Tree.fork) 4 := by
    refine guide.extract in2_10 ?_
    apply congrArg (@Dot.point (Bin Unit → (Ground Nat → Branch) → Branch))
    funext y g
    cases y
    change Shape.spray (put ()) (fun i => g (.up i)) =
      Shape.spray (put ()) (fun i => toBranch (ofBranch (g (.up i))))
    exact congrArg _ (funext fun _ => (to_of_branch _).symm)
  exact (a.ap (supplied in2_2) ((Domain.num.fn tree).fn tree)).weaken (by decide)
end
end Fusion.Bridge

/- FusionTraces -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

abbrev Two := Nat × Nat

abbrev Three := Nat × Two

abbrev Four := Nat × Three

abbrev Bare := Three ⊕ (Four ⊕ (Two ⊕ (Three ⊕ (Three ⊕ Two))))

abbrev Unary := Two ⊕ Four

abbrev Trace := Shape (Bin Bare) (Bin Unary) (Bin Unit) (Bin Empty)

def simple : Bare → Net
  | .inl (d,i,j) => .equal d i j
  | .inr (.inl (d,f,i,j)) => .apply d f i j
  | .inr (.inr (.inl (i,j))) => .after i j
  | .inr (.inr (.inr (.inl (i,j,k)))) => .sum i j k
  | .inr (.inr (.inr (.inr (.inl (i,j,k))))) => .product i j k
  | .inr (.inr (.inr (.inr (.inr (i,j))))) => .probe i j

def wrap : Unary → Net → Net
  | .inl (d,i) => .hide d i
  | .inr (d,i,j,k) => .access d i j k

def toTrace : Net → Trace :=
  Net.rec (motive := fun _ => Trace)
    (fun d i j => .atom (put (Sum.inl (d,i,j) : Bare)))
    (fun d f i j => .atom (put (Sum.inr (.inl (d,f,i,j)) : Bare)))
    (fun i j => .atom (put (Sum.inr (.inr (.inl (i,j))) : Bare)))
    (fun i j k => .atom (put (Sum.inr (.inr (.inr (.inl (i,j,k)))) : Bare)))
    (fun i j k => .atom (put (Sum.inr (.inr (.inr (.inr (.inl (i,j,k))))) : Bare)))
    (fun i j => .atom (put (Sum.inr (.inr (.inr (.inr (.inr (i,j))))) : Bare)))
    (fun _ _ p q => .bridge (put ()) p q)
    (fun d i _ p => .pendant (put (Sum.inl (d,i) : Unary)) p)
    (fun d i j k _ p => .pendant (put (Sum.inr (d,i,j,k) : Unary)) p)

def ofTrace : Trace → Net :=
  Shape.rec (motive := fun _ => Net) (fun a => simple (get Bare a))
    (fun a _ p => wrap (get Unary a) p)
    (fun _ _ _ => Net.deny)
    (fun a _ _ => Empty.elim (get Empty a))

theorem simpleTo (a : Bare) : toTrace (simple a) = .atom (put a) := by
  rcases a with h|h|h|h|h|h <;> rfl

theorem wrapTo (a : Unary) (p) : toTrace (wrap a p) = .pendant (put a) (toTrace p) := by
  cases a <;> rfl

theorem trace_round (t) : toTrace (ofTrace t) = t := by
  induction t with
  | atom a => exact (simpleTo _).trans (congrArg Shape.atom (put_forth a))
  | pendant a s h =>
    change toTrace (wrap (get Unary a) (ofTrace s)) = _
    rw [wrapTo,put_forth,h]
  | bridge a s t h u =>
    cases a
    change Shape.bridge (put ()) (toTrace (ofTrace s)) (toTrace (ofTrace t)) = _
    rw [h,u]
    rfl
  | spray a => exact (get Empty a).elim

theorem net_round (q) : ofTrace (toTrace q) = q := by
  induction q with
  | deny _ _ p q => exact congr (congrArg Net.deny p) q
  | hide d i _ ih => exact congrArg (Net.hide d i) ih
  | access d i j k _ ih => exact congrArg (Net.access d i j k) ih
  | _ => rfl

instance : Vessel Net where
  carrier := Trace
  put := toTrace
  get := ofTrace
  back := net_round
  forth := trace_round
end
end Fusion.Bridge

/- FusionNetworks -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem two : Domain Two 2 := Domain.num.prod Domain.num

theorem three : Domain Three 3 := Domain.num.prod two

theorem four : Domain Four 4 := Domain.num.prod three

theorem bare : Domain Bare 8 := three.sum (four.sum (two.sum (three.sum (three.sum two))))

theorem unary : Domain Unary 5 := two.sum four

theorem panel : Presented (labels Bare Unary Unit Empty) 10 :=
  bare.four unary Domain.unit Domain.nil

theorem net : Domain Net 11 := panel.domain in2_6 rfl

theorem simpleReady : Source simple 11 := by
  refine panel.extract in2_7 ?_
  apply congrArg (@Dot.point (Bin Bare → Trace))
  funext a
  exact ((simpleTo _).trans (congrArg Shape.atom (put_forth a))).symm

theorem wrapReady : Source wrap 11 := by
  refine panel.extract in2_8 ?_
  apply congrArg (@Dot.point (Bin Unary → Trace → Trace))
  funext a p
  change Shape.pendant a p = toTrace (wrap (get Unary a) (ofTrace p))
  rw [wrapTo,put_forth,trace_round]

theorem deny : Source Net.deny 15 := by
  have d : Source (fun _ : Unit => Net.deny) 11 := by
    refine panel.extract in2_9 ?_
    apply congrArg (@Dot.point (Bin Unit → Trace → Trace → Trace))
    funext a p q
    cases a
    change Shape.bridge _ p q =
        Shape.bridge (put ()) (toTrace (ofTrace p)) (toTrace (ofTrace q))
    rw [trace_round,trace_round]
    rfl
  exact (d.ap (supplied in2_2) (net.fn (net.fn net))).weaken (by decide)
end
end Fusion.Bridge

/- FusionLetters -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

inductive Word where
  | letter (m : Mark)
  | join (a b : Word)

def alphabet : Algebra := ⟨Word,Word.letter,Word.join⟩

def read (a : Algebra) : Word → a.space
  | .letter x => a.input x
  | .join u v => a.mix (read a u) (read a v)

def phrase : Word → Message
  | .letter x => send x
  | .join x y => tie (phrase x) (phrase y)

theorem interprets (a : Algebra) (w : Word) : (phrase w).val a = read a w := by
  induction w with
  | letter => rfl
  | join x y h k => exact congr (congrArg a.mix h) k

theorem captures (w : Word) : (phrase w).val alphabet = w := by
  induction w with
  | letter => rfl
  | join x y h k => exact congr (congrArg Word.join h) k

theorem determined (m : Message) : phrase (m.val alphabet) = m := by
  refine Subtype.ext (funext fun a => (interprets a _).trans ?_)
  exact m.property alphabet a (read a) (fun _ => rfl) (fun _ _ => rfl)

abbrev Ink := Shape (Bin Mark) (Bin Empty) (Bin Unit) (Bin Empty)

def encode : Word → Ink
  | .letter m => .atom (put m)
  | .join s t => .bridge (put ()) (encode s) (encode t)

def decode : Ink → Word :=
  Shape.rec (motive := fun _ => Word)
    (fun x => .letter (get Mark x)) (fun a _ _ => (get Empty a).elim)
    (fun _ _ _ => Word.join) (fun a _ _ => (get Empty a).elim)

theorem correctWord (w) : decode (encode w) = w := by
  induction w with
  | letter m => exact congrArg Word.letter (put_back m)
  | join _ _ i j => exact congr (congrArg Word.join i) j

theorem correctInk (t) : encode (decode t) = t := by
  induction t with
  | atom x => exact congrArg Shape.atom (put_forth x)
  | pendant a => exact (get Empty a).elim
  | spray a => exact (get Empty a).elim
  | bridge x a b i j =>
    cases x
    change encode (Word.join (decode a) (decode b)) = _
    rw [encode,i,j]
    rfl

instance (priority := high) : Vessel Message where
  carrier := Ink
  put m := encode (m.val alphabet)
  get t := phrase (decode t)
  back m := (congrArg phrase (correctWord _)).trans (determined m)
  forth t := (congrArg encode (captures _)).trans (correctInk t)

theorem letters (a : Domain Mark 2) : Presented (labels Mark Empty Unit Empty) 4 :=
  a.four Domain.nil Domain.unit Domain.nil

theorem msgType (a : Domain Mark 2) : Domain Message 5 :=
  (letters a).domain in2_6 rfl

theorem mail (a : Domain Mark 2) : Source send 5 := by
  refine (letters a).extract in2_7 ?_
  apply congrArg (@Dot.point (Bin Mark → Ink))
  funext m
  change Shape.atom m = encode (.letter (get Mark m))
  rw [encode,put_forth]

theorem combineMessages (a : Domain Mark 2) : Source tie 10 := by
  have l : Source (fun _ : Unit => tie) 5 := by
    refine (letters a).extract in2_9 ?_
    apply congrArg (@Dot.point (Bin Unit → Ink → Ink → Ink))
    funext x p q
    cases x
    have h (t : Ink) : encode ((phrase (decode t)).val alphabet) = t :=
      (congrArg encode (captures (decode t))).trans (correctInk t)
    have j := congr (congrArg (Shape.bridge (put ())) (h p).symm) (h q).symm
    exact j
  have t := msgType a
  exact (l.ap (supplied in2_2) (t.fn (t.fn t))).weaken (by decide)
end
end Fusion.Bridge

/- FusionWalk -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem visitReady : Source visit 100 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → (Nat → Nat))
  have r2 := here s (Nat → (Nat → Nat))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := (Fusion.number 0).use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have r8 := r6.ap r5 d7
  have r9 := r8.ap r4 Domain.num
  have r10 := r9.iterate r4 r6 Domain.num (fun k => batch k.1.2 k.2) (fun _ => rfl) (fun _ _ => rfl)
  have r11 := (Fusion.number 2).use s3
  have r12 := r10.advance
  have r13 := (supplied in5_5).use s3
  have r14 := r13.ap r11 d7
  have r15 := r14.ap r12 Domain.num
  have r16 := Domain.num.lam Domain.num r15
  have d17 := Domain.num.fn d7
  have r18 := d17.lam d7 r16
  exact r18.weaken (by decide)
end
end Fusion.Bridge

/- FusionTraversal -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem maxPlus (a b c : Nat) : max a b + c = max (a+c) (b+c) := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.add_le_add_right h c)]
  rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.add_le_add_right h c)]

def fold {A : Type} (z : A) (g : (Nat → A) → A) : Tree → A :=
  Tree.rec (motive := fun _ => A) z (fun _ r => g r)

theorem foldUnique {A : Type} (z : A) (g : (Nat → A) → A) (r : Tree → A) :
    (r .tip = z ∧ ∀ f, r (.fork f) = g fun i => r (f i)) ↔ r = fold z g := by
  constructor
  · rintro ⟨h,a⟩
    funext t
    induction t with
    | tip => exact h
    | fork f ih => exact (a f).trans (congrArg g (funext ih))
  rintro rfl
  exact ⟨rfl,fun _ => rfl⟩

theorem accRule {A : Type _} (r : A → A → Prop) (x : A) :
    (∀ q : A → Prop, (∀ z, (∀ y, r y z → q y) → q z) → q x) ↔ Acc r x := by
  constructor
  · exact fun h => h (Acc r) Acc.intro
  intro h q a
  induction h with | intro z _ ih => exact a z ih

theorem foldReady {A : Type} [Vessel A] {k} (da : Domain A k) : Source (@fold A) (k+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s A
  have r2 := here s A
  let s3 := push s1 ((Nat → A) → A)
  have r4 := here s1 ((Nat → A) → A)
  let s5 := push s3 (Tree → A)
  have r6 := here s3 (Tree → A)
  have r7 := tip.use s5
  have r8 := r6.ap r7 da
  have r9 := r2.under ((Nat → A) → A)
  have r10 := r9.under (Tree → A)
  have r11 := r8.test r10
  let s12 := push s5 (Nat → Tree)
  have r13 := here s5 (Nat → Tree)
  have r14 := fork.use s12
  have r15 := r14.ap r13 tree
  have r16 := r6.under (Nat → Tree)
  have r17 := r16.ap r15 da
  have r19 := here s12 Nat
  have r20 := r13.under Nat
  have r21 := r20.ap r19 tree
  have r22 := r16.under Nat
  have r23 := r22.ap r21 da
  have r24 := Domain.num.lam da r23
  have r25 := r4.under (Tree → A)
  have r26 := r25.under (Nat → Tree)
  have r27 := r26.ap r24 da
  have r28 := r17.test r27
  have d29 := Domain.num.fn tree
  have r30 := d29.all r28
  have r31 := r11.both r30
  have d32 := tree.fn da
  have r33 := d32.solve r31 (out:=fun i => fold i.1.2 i.2) (fun i => foldUnique i.1.2 i.2)
  have d34 := Domain.num.fn da
  have d35 := d34.fn da
  have r36 := d35.lam d32 r33
  have d37 := d35.fn d32
  have r38 := da.lam d37 r36
  exact r38.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem runReady : Source run 250 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have r3 := visitReady.use s1
  have r4 := (foldReady (Domain.num.fn Domain.num)).use s1
  have d5 := Domain.num.fn Domain.num
  have d6 := Domain.num.fn d5
  have d7 := d6.fn d5
  have d8 := tree.fn d5
  have d9 := d7.fn d8
  have r10 := r4.ap r2 d9
  have r11 := r10.ap r3 d8
  have r12 := d5.lam d8 r11
  exact r12.weaken (by decide)

theorem accReady {A : Type _} [Vessel A] {k} (da : Domain A k) : Source (@Acc A) (k+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s (A → (A → Prop))
  have r2 := here s (A → (A → Prop))
  let s3 := push s1 A
  have r4 := here s1 A
  let s5 := push s3 (A → Prop)
  have r6 := here s3 (A → Prop)
  let s7 := push s5 A
  have r8 := here s5 A
  have r10 := here s7 A
  have r11 := r2.under A
  have r12 := r11.under (A → Prop)
  have r13 := r12.under A
  have r14 := r13.under A
  have d15 := da.fn Domain.logic
  have r16 := r14.ap r10 d15
  have r17 := r8.under A
  have r18 := r16.ap r17 Domain.logic
  have r19 := r6.under A
  have r20 := r19.under A
  have r21 := r20.ap r10 Domain.logic
  have r22 := r18.imp r21
  have r23 := da.all r22
  have r24 := r19.ap r8 Domain.logic
  have r25 := r23.imp r24
  have r26 := da.all r25
  have r27 := r4.under (A → Prop)
  have r28 := r6.ap r27 Domain.logic
  have r29 := r26.imp r28
  have r30 := d15.all r29
  have r31 := da.lam Domain.logic r30
  have d32 := da.fn d15
  have r33 := d32.lam d15 r31
  refine Hit.weaken (Hit.eqn r33 ?_) (by simp only [maxPlus,Nat.max_le];omega)
  intro i;funext r x; exact propext (accRule r x)
end
end Fusion.Bridge

/- FusionLinks -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem packReady : Source pack 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := (supplied in5_0).use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have r8 := r5.ap r6 d7
  have r9 := r8.ap r4 Domain.num
  have r10 := (supplied in5_2).use s3
  have r11 := r10.ap r9 d7
  have r12 := r11.ap r9 Domain.num
  have r13 := r5.ap r12 d7
  have r14 := r13.ap r6 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  have r16 := Domain.num.lam d7 r15
  exact r16.weaken (by decide)

theorem leadReady {A : Type} [Vessel A] {k} (da : Domain A k) : Source (@ahead A) (k+60) := by
  intro α β
  let s := openLab α β
  let s1 := push s A
  have r2 := here s A
  let s3 := push s1 (Nat → A)
  have r4 := here s1 (Nat → A)
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := (Fusion.number 0).use s5
  have r8 := r6.test r7
  have r9 := (Fusion.number 1).use s5
  have r10 := (supplied in5_1).use s5
  have d11 := Domain.num.fn Domain.num
  have r12 := r10.ap r6 d11
  have r13 := r12.ap r9 Domain.num
  have r14 := r4.under Nat
  have r15 := r14.ap r13 da
  have r16 := r2.under (Nat → A)
  have r17 := r16.under Nat
  have r18 := r8.choose r17 r15
  have r19 := Domain.num.lam da r18
  have d20 := Domain.num.fn da
  have r21 := d20.lam d20 r19
  have d22 := d20.fn d20
  have r23 := da.lam d22 r21
  refine Hit.weaken (Hit.eqn r23 ?_) (by simp only [maxPlus,Nat.max_le];omega)
  intro j;funext x g i;cases i with
  | zero => exact ite_eq_left rfl
  | succ j => exact ite_eq_right (Nat.succ_ne_zero j)

theorem equalReady : Source Net.equal 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := r4.under Nat
  have r8 := r7.pair r6
  have r9 := r2.under Nat
  have r10 := r9.under Nat
  have r11 := r10.pair r8
  have d12 := Domain.num.prod Domain.num
  have d13 := Domain.num.prod d12
  have d14 := Domain.num.prod d13
  have d15 := d13.sum d12
  have d16 := d13.sum d15
  have d17 := d12.sum d16
  have d18 := d14.sum d17
  have r19 := r11.inl d18
  have r20 := simpleReady.use s5
  have r21 := r20.ap r19 net
  have r22 := Domain.num.lam net r21
  have d23 := Domain.num.fn net
  have r24 := Domain.num.lam d23 r22
  have d25 := Domain.num.fn d23
  have r26 := Domain.num.lam d25 r24
  exact r26.weaken (by decide)

theorem applyReady : Source Net.apply 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := r6.under Nat
  have r10 := r9.pair r8
  have r11 := r4.under Nat
  have r12 := r11.under Nat
  have r13 := r12.pair r10
  have r14 := r2.under Nat
  have r15 := r14.under Nat
  have r16 := r15.under Nat
  have r17 := r16.pair r13
  have d18 := Domain.num.prod Domain.num
  have d19 := Domain.num.prod d18
  have d20 := d19.sum d18
  have d21 := d19.sum d20
  have d22 := d18.sum d21
  have r23 := r17.inl d22
  have r24 := r23.inr d19
  have r25 := simpleReady.use s7
  have r26 := r25.ap r24 net
  have r27 := Domain.num.lam net r26
  have d28 := Domain.num.fn net
  have r29 := Domain.num.lam d28 r27
  have d30 := Domain.num.fn d28
  have r31 := Domain.num.lam d30 r29
  have d32 := Domain.num.fn d30
  have r33 := Domain.num.lam d32 r31
  exact r33.weaken (by decide)

theorem afterReady : Source Net.after 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := r2.under Nat
  have r6 := r5.pair r4
  have d7 := Domain.num.prod Domain.num
  have d8 := Domain.num.prod d7
  have d9 := d8.sum d7
  have d10 := d8.sum d9
  have r11 := r6.inl d10
  have d12 := Domain.num.prod d8
  have r13 := r11.inr d12
  have r14 := r13.inr d8
  have r15 := simpleReady.use s3
  have r16 := r15.ap r14 net
  have r17 := Domain.num.lam net r16
  have d18 := Domain.num.fn net
  have r19 := Domain.num.lam d18 r17
  exact r19.weaken (by decide)

theorem sumReady : Source Net.sum 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := r4.under Nat
  have r8 := r7.pair r6
  have r9 := r2.under Nat
  have r10 := r9.under Nat
  have r11 := r10.pair r8
  have d12 := Domain.num.prod Domain.num
  have d13 := Domain.num.prod d12
  have d14 := d13.sum d12
  have r15 := r11.inl d14
  have r16 := r15.inr d12
  have d17 := Domain.num.prod d13
  have r18 := r16.inr d17
  have r19 := r18.inr d13
  have r20 := simpleReady.use s5
  have r21 := r20.ap r19 net
  have r22 := Domain.num.lam net r21
  have d23 := Domain.num.fn net
  have r24 := Domain.num.lam d23 r22
  have d25 := Domain.num.fn d23
  have r26 := Domain.num.lam d25 r24
  exact r26.weaken (by decide)

theorem productReady : Source Net.product 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := r4.under Nat
  have r8 := r7.pair r6
  have r9 := r2.under Nat
  have r10 := r9.under Nat
  have r11 := r10.pair r8
  have d12 := Domain.num.prod Domain.num
  have r13 := r11.inl d12
  have d14 := Domain.num.prod d12
  have r15 := r13.inr d14
  have r16 := r15.inr d12
  have d17 := Domain.num.prod d14
  have r18 := r16.inr d17
  have r19 := r18.inr d14
  have r20 := simpleReady.use s5
  have r21 := r20.ap r19 net
  have r22 := Domain.num.lam net r21
  have d23 := Domain.num.fn net
  have r24 := Domain.num.lam d23 r22
  have d25 := Domain.num.fn d23
  have r26 := Domain.num.lam d25 r24
  exact r26.weaken (by decide)

theorem probeReady : Source Net.probe 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := r2.under Nat
  have r6 := r5.pair r4
  have d7 := Domain.num.prod Domain.num
  have d8 := Domain.num.prod d7
  have r9 := r6.inr d8
  have r10 := r9.inr d8
  have r11 := r10.inr d7
  have d12 := Domain.num.prod d8
  have r13 := r11.inr d12
  have r14 := r13.inr d8
  have r15 := simpleReady.use s3
  have r16 := r15.ap r14 net
  have r17 := Domain.num.lam net r16
  have d18 := Domain.num.fn net
  have r19 := Domain.num.lam d18 r17
  exact r19.weaken (by decide)

theorem hideReady : Source Net.hide 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Net
  have r6 := here s3 Net
  have r7 := r2.under Nat
  have r8 := r7.under Net
  have r9 := r4.under Net
  have r10 := r8.pair r9
  have d11 := Domain.num.prod Domain.num
  have d12 := Domain.num.prod d11
  have d13 := Domain.num.prod d12
  have r14 := r10.inl d13
  have r15 := wrapReady.use s5
  have d16 := net.fn net
  have r17 := r15.ap r14 d16
  have r18 := r17.ap r6 net
  have r19 := net.lam net r18
  have r20 := Domain.num.lam d16 r19
  have d21 := Domain.num.fn d16
  have r22 := Domain.num.lam d21 r20
  exact r22.weaken (by decide)

theorem accessReady : Source Net.access 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Net
  have r10 := here s7 Net
  have r11 := r6.under Nat
  have r12 := r11.under Net
  have r13 := r8.under Net
  have r14 := r12.pair r13
  have r15 := r4.under Nat
  have r16 := r15.under Nat
  have r17 := r16.under Net
  have r18 := r17.pair r14
  have r19 := r2.under Nat
  have r20 := r19.under Nat
  have r21 := r20.under Nat
  have r22 := r21.under Net
  have r23 := r22.pair r18
  have d24 := Domain.num.prod Domain.num
  have r25 := r23.inr d24
  have r26 := wrapReady.use s9
  have d27 := net.fn net
  have r28 := r26.ap r25 d27
  have r29 := r28.ap r10 net
  have r30 := net.lam net r29
  have r31 := Domain.num.lam d27 r30
  have d32 := Domain.num.fn d27
  have r33 := Domain.num.lam d32 r31
  have d34 := Domain.num.fn d32
  have r35 := Domain.num.lam d34 r33
  have d36 := Domain.num.fn d34
  have r37 := Domain.num.lam d36 r35
  exact r37.weaken (by decide)
end
end Fusion.Bridge

/- FusionRouting -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

def labelsNet (g : Net → Nat) :=
  (∀ d i j, g (.equal d i j) = (pack 0 (pack d (pack i j)))) ∧
  (∀ d f i j, g (.apply d f i j) = (pack 1 (pack d (pack f (pack i j))))) ∧
  (∀ i j, g (.after i j) = (pack 2 (pack i j))) ∧
  (∀ i j k, g (.sum i j k) = (pack 3 (pack i (pack j k)))) ∧
  (∀ i j k, g (.product i j k) = (pack 4 (pack i (pack j k)))) ∧
  (∀ i j, g (.probe i j) = (pack 5 (pack i j))) ∧
  (∀ p q, g (.deny p q) = (pack 6 (pack (g p) (g q)))) ∧
  (∀ d i p, g (.hide d i p) = (pack 7 (pack d (pack i (g p))))) ∧
  (∀ d i j k p, g (.access d i j k p) = (pack 8 (pack d (pack i (pack j (pack k (g p)))))))

theorem labellingReady : Source labelsNet 180 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Net → Nat)
  have r2 := here s (Net → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := equalReady.use s7
  have r10 := r4.under Nat
  have r11 := r10.under Nat
  have d12 := Domain.num.fn net
  have d13 := Domain.num.fn d12
  have r14 := r9.ap r11 d13
  have r15 := r6.under Nat
  have r16 := r14.ap r15 d12
  have r17 := r16.ap r8 net
  have r18 := r2.under Nat
  have r19 := r18.under Nat
  have r20 := r19.under Nat
  have r21 := r20.ap r17 Domain.num
  have r22 := (Fusion.number 0).use s7
  have r23 := packReady.use s7
  have d24 := Domain.num.fn Domain.num
  have r25 := r23.ap r15 d24
  have r26 := r25.ap r8 Domain.num
  have r27 := r23.ap r11 d24
  have r28 := r27.ap r26 Domain.num
  have r29 := r23.ap r22 d24
  have r30 := r29.ap r28 Domain.num
  have r31 := r21.test r30
  have r32 := Domain.num.all r31
  have r33 := Domain.num.all r32
  have r34 := Domain.num.all r33
  let s35 := push s7 Nat
  have r36 := here s7 Nat
  have r37 := applyReady.use s35
  have r38 := r11.under Nat
  have d39 := Domain.num.fn d13
  have r40 := r37.ap r38 d39
  have r41 := r15.under Nat
  have r42 := r40.ap r41 d13
  have r43 := r8.under Nat
  have r44 := r42.ap r43 d12
  have r45 := r44.ap r36 net
  have r46 := r20.under Nat
  have r47 := r46.ap r45 Domain.num
  have r48 := (Fusion.number 1).use s35
  have r49 := packReady.use s35
  have r50 := r49.ap r43 d24
  have r51 := r50.ap r36 Domain.num
  have r52 := r49.ap r41 d24
  have r53 := r52.ap r51 Domain.num
  have r54 := r49.ap r38 d24
  have r55 := r54.ap r53 Domain.num
  have r56 := r49.ap r48 d24
  have r57 := r56.ap r55 Domain.num
  have r58 := r47.test r57
  have r59 := Domain.num.all r58
  have r60 := Domain.num.all r59
  have r61 := Domain.num.all r60
  have r62 := Domain.num.all r61
  have r63 := afterReady.use s5
  have r64 := r63.ap r10 d12
  have r65 := r64.ap r6 net
  have r66 := r19.ap r65 Domain.num
  have r67 := (Fusion.number 2).use s5
  have r68 := packReady.use s5
  have r69 := r68.ap r10 d24
  have r70 := r69.ap r6 Domain.num
  have r71 := r68.ap r67 d24
  have r72 := r71.ap r70 Domain.num
  have r73 := r66.test r72
  have r74 := Domain.num.all r73
  have r75 := Domain.num.all r74
  have r76 := sumReady.use s7
  have r77 := r76.ap r11 d13
  have r78 := r77.ap r15 d12
  have r79 := r78.ap r8 net
  have r80 := r20.ap r79 Domain.num
  have r81 := (Fusion.number 3).use s7
  have r82 := r23.ap r81 d24
  have r83 := r82.ap r28 Domain.num
  have r84 := r80.test r83
  have r85 := Domain.num.all r84
  have r86 := Domain.num.all r85
  have r87 := Domain.num.all r86
  have r88 := productReady.use s7
  have r89 := r88.ap r11 d13
  have r90 := r89.ap r15 d12
  have r91 := r90.ap r8 net
  have r92 := r20.ap r91 Domain.num
  have r93 := (Fusion.number 4).use s7
  have r94 := r23.ap r93 d24
  have r95 := r94.ap r28 Domain.num
  have r96 := r92.test r95
  have r97 := Domain.num.all r96
  have r98 := Domain.num.all r97
  have r99 := Domain.num.all r98
  have r100 := probeReady.use s5
  have r101 := r100.ap r10 d12
  have r102 := r101.ap r6 net
  have r103 := r19.ap r102 Domain.num
  have r104 := (Fusion.number 5).use s5
  have r105 := r68.ap r104 d24
  have r106 := r105.ap r70 Domain.num
  have r107 := r103.test r106
  have r108 := Domain.num.all r107
  have r109 := Domain.num.all r108
  let s110 := push s1 Net
  have r111 := here s1 Net
  let s112 := push s110 Net
  have r113 := here s110 Net
  have r114 := deny.use s112
  have r115 := r111.under Net
  have d116 := net.fn net
  have r117 := r114.ap r115 d116
  have r118 := r117.ap r113 net
  have r119 := r2.under Net
  have r120 := r119.under Net
  have r121 := r120.ap r118 Domain.num
  have r122 := (Fusion.number 6).use s112
  have r123 := r120.ap r115 Domain.num
  have r124 := r120.ap r113 Domain.num
  have r125 := packReady.use s112
  have r126 := r125.ap r123 d24
  have r127 := r126.ap r124 Domain.num
  have r128 := r125.ap r122 d24
  have r129 := r128.ap r127 Domain.num
  have r130 := r121.test r129
  have r131 := net.all r130
  have r132 := net.all r131
  let s133 := push s5 Net
  have r134 := here s5 Net
  have r135 := hideReady.use s133
  have r136 := r10.under Net
  have d137 := Domain.num.fn d116
  have r138 := r135.ap r136 d137
  have r139 := r6.under Net
  have r140 := r138.ap r139 d116
  have r141 := r140.ap r134 net
  have r142 := r19.under Net
  have r143 := r142.ap r141 Domain.num
  have r144 := (Fusion.number 7).use s133
  have r145 := r142.ap r134 Domain.num
  have r146 := packReady.use s133
  have r147 := r146.ap r139 d24
  have r148 := r147.ap r145 Domain.num
  have r149 := r146.ap r136 d24
  have r150 := r149.ap r148 Domain.num
  have r151 := r146.ap r144 d24
  have r152 := r151.ap r150 Domain.num
  have r153 := r143.test r152
  have r154 := net.all r153
  have r155 := Domain.num.all r154
  have r156 := Domain.num.all r155
  let s157 := push s35 Net
  have r158 := here s35 Net
  have r159 := accessReady.use s157
  have r160 := r38.under Net
  have d161 := Domain.num.fn d137
  have d162 := Domain.num.fn d161
  have r163 := r159.ap r160 d162
  have r164 := r41.under Net
  have r165 := r163.ap r164 d161
  have r166 := r43.under Net
  have r167 := r165.ap r166 d137
  have r168 := r36.under Net
  have r169 := r167.ap r168 d116
  have r170 := r169.ap r158 net
  have r171 := r46.under Net
  have r172 := r171.ap r170 Domain.num
  have r173 := (Fusion.number 8).use s157
  have r174 := r171.ap r158 Domain.num
  have r175 := packReady.use s157
  have r176 := r175.ap r168 d24
  have r177 := r176.ap r174 Domain.num
  have r178 := r175.ap r166 d24
  have r179 := r178.ap r177 Domain.num
  have r180 := r175.ap r164 d24
  have r181 := r180.ap r179 Domain.num
  have r182 := r175.ap r160 d24
  have r183 := r182.ap r181 Domain.num
  have r184 := r175.ap r173 d24
  have r185 := r184.ap r183 Domain.num
  have r186 := r172.test r185
  have r187 := net.all r186
  have r188 := Domain.num.all r187
  have r189 := Domain.num.all r188
  have r190 := Domain.num.all r189
  have r191 := Domain.num.all r190
  have r192 := r156.both r191
  have r193 := r132.both r192
  have r194 := r109.both r193
  have r195 := r99.both r194
  have r196 := r87.both r195
  have r197 := r75.both r196
  have r198 := r62.both r197
  have r199 := r34.both r198
  have d200 := net.fn Domain.num
  have r201 := d200.lam Domain.logic r199
  exact r201.weaken (by decide)

theorem labellingUnique (g : Net → Nat) : labelsNet g ↔ g = port := by
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    funext q
    induction q with
    | equal d i j => exact h₀ d i j
    | apply d f i j => exact h₁ d f i j
    | after i j => exact h₂ i j
    | sum i j k => exact h₃ i j k
    | product i j k => exact h₄ i j k
    | probe i j => exact h₅ i j
    | deny p q a b => rw [h₆,a,b];rfl
    | hide d i p a => rw [h₇,a];rfl
    | access d i j k p a => rw [h₈,a];rfl
  rintro rfl
  exact ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem portReady : Source port 210 :=
  ((net.fn Domain.num).cutoff labellingReady labellingUnique).weaken (by decide)

theorem plugUnique (i : Nat) (x : Net) :
    (port x = i ∨ (¬∃ y, port y = i) ∧ x = .after 1 2) ↔ x = plug i := by
  by_cases h : ∃ q, port q = i
  · obtain ⟨q,rfl⟩ := h
    rw [plugged]
    exact ⟨fun a => a.elim port_unique (fun b => False.elim (b.1 ⟨q,rfl⟩)),
      fun b => .inl (congrArg port b)⟩
  rw [plug,dite_eq_right h]
  exact ⟨fun a => a.elim (fun b => False.elim (h ⟨x,b⟩)) And.right,fun b => .inr ⟨h,b⟩⟩

theorem plugReady : Source plug 400 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Net
  have r4 := here s1 Net
  have r5 := portReady.use s3
  have r6 := r5.ap r4 Domain.num
  have r7 := r2.under Net
  have r8 := r6.test r7
  have r10 := here s3 Net
  have r11 := r5.under Net
  have r12 := r11.ap r10 Domain.num
  have r13 := r7.under Net
  have r14 := r12.test r13
  have r15 := net.some r14
  have r16 := r15.neg
  have r17 := (Fusion.number 1).use s3
  have r18 := (Fusion.number 2).use s3
  have r19 := afterReady.use s3
  have d20 := Domain.num.fn net
  have r21 := r19.ap r17 d20
  have r22 := r21.ap r18 net
  have r23 := r4.test r22
  have r24 := r16.both r23
  have r25 := r8.either r24
  have r26 := net.solve r25 (out:=fun k => plug k.2) (fun k => plugUnique k.2)
  have r27 := Domain.num.lam net r26
  exact r27.weaken (by decide)
end
end Fusion.Bridge

/- FusionDescent -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem choiceReady : Source chosen 130 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := r2.advance
  have r5 := here s1 Nat
  have r6 := Domain.num.lam Domain.num r5
  have r7 := (leadReady Domain.num).use s1
  have d8 := Domain.num.fn Domain.num
  have d9 := d8.fn d8
  have r10 := r7.ap r3 d9
  have r11 := r10.ap r6 d8
  have r12 := Domain.num.lam d8 r11
  exact r12.weaken (by decide)

def branchAt (r : Edge) (g : Nat → Tree) (x : Nat) :=
  if Acc r x then
    Tree.fork fun i => if r (chosen x i) x then g (chosen x i) else .tip
  else Tree.tip

theorem expandDescend (r : Edge) (x : Nat) : descend r x = branchAt r (descend r) x := by
  by_cases h : Acc r x
  · rw [branchAt,ite_eq_left h,restored h]
  rw [branchAt,ite_eq_right h,descend,dite_eq_right h]

theorem descentUnique (r : Edge) (g : Nat → Tree) :
    (∀ x, g x = branchAt r g x) ↔ g = descend r := by
  constructor
  · intro e
    funext x
    by_cases h : Acc r x
    · induction h with
      | intro x a ih =>
        have b : Acc r x := Acc.intro x a
        rw [e,branchAt,ite_eq_left b,restored b]
        apply congrArg Tree.fork
        funext i
        by_cases c : r (chosen x i) x
        · rw [ite_eq_left c,ite_eq_left c,ih _ c]
        rw [ite_eq_right c,ite_eq_right c]
    rw [e,expandDescend,branchAt,branchAt,ite_eq_right h,ite_eq_right h]
  rintro rfl
  exact expandDescend r

theorem descentReady : Source descend 500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → (Nat → Prop))
  have r2 := here s (Nat → (Nat → Prop))
  let s3 := push s1 (Nat → Tree)
  have r4 := here s1 (Nat → Tree)
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := (accReady Domain.num).use s5
  have r8 := r2.under (Nat → Tree)
  have r9 := r8.under Nat
  have d10 := Domain.num.fn Domain.logic
  have r11 := r7.ap r9 d10
  have r12 := r11.ap r6 Domain.logic
  let s13 := push s5 Nat
  have r14 := here s5 Nat
  have r15 := choiceReady.use s13
  have r16 := r6.under Nat
  have d17 := Domain.num.fn Domain.num
  have r18 := r15.ap r16 d17
  have r19 := r18.ap r14 Domain.num
  have r20 := r9.under Nat
  have r21 := r20.ap r19 d10
  have r22 := r21.ap r16 Domain.logic
  have r23 := r4.under Nat
  have r24 := r23.under Nat
  have r25 := r24.ap r19 tree
  have r26 := tip.use s13
  have r27 := r22.choose r25 r26
  have r28 := Domain.num.lam tree r27
  have r29 := fork.use s5
  have r30 := r29.ap r28 tree
  have r31 := r23.ap r6 tree
  have r32 := tip.use s5
  have r33 := r12.choose r30 r32
  have r34 := r31.test r33
  have r35 := Domain.num.all r34
  have d36 := Domain.num.fn tree
  have r37 := d36.solve r35 (out:=fun k => descend k.2) (fun k => descentUnique k.2)
  have d38 := Domain.num.fn d10
  have r39 := d38.lam d36 r37
  exact r39.weaken (by decide)
end
end Fusion.Bridge

/- FusionLadders -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem native0 : layer.{0} ∈ recipes :=
  List.mem_append_right _ (show layer.{0} ∈ strata from by
    exact List.mem_cons_self)

theorem ground0 : Domain (Type 0) 1 :=
  stocked (useKit native0 (by exact List.mem_cons_self))

theorem samples0 : Domain Sample.{0} 1 :=
  stocked (useKit native0 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem design0 : Source (fun t : Sample.{0} => t.1) 1 :=
  supplied (useKit native0 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem duo0 : Source (@Prod.{0,0}) 1 :=
  supplied (useKit native0 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem mapsTo0 : Source (fun A B : (Type 0) => (A → B)) 1 :=
  supplied (useKit native0 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem array0 : Source (@List.{0}) 1 :=
  supplied (useKit native0 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem combine0 : Source (@combine.{0}) 1 :=
  supplied (useKit native0 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem constant0 : Source (@constant.{0}) 1 :=
  supplied (useKit native0 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem seriesOf0 : Source (@seriesOf.{0}) 1 :=
  supplied (useKit native0 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem pushInto0 : Source (@pushInto.{0}) 1 :=
  supplied (useKit native0 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem applyAt0 : Source (@applyAt.{0}) 1 :=
  supplied (useKit native0 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung0 : climb.{0} ∈ recipes :=
  List.mem_append_right _ (show climb.{0} ∈ strata from by
    iterate 1 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem case0 : Source (@caseUp.{0}) 1 :=
  supplied (useKit rung0 (by exact List.mem_cons_self))

theorem label0 : Source (@labelUp.{0}) 1 :=
  supplied (useKit rung0 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem level0 : Source (Type 0) 1 :=
  supplied (useKit rung0 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem sample0 : Source Sample.{0} 1 :=
  supplied (useKit rung0 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link00 : exchange.{0,0} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,0} ∈ strata from by
    iterate 2 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted00 : Source (@takeUp.{0,0}) 1 :=
  supplied (useKit link00 (by exact List.mem_cons_self))

theorem shift00 : Source (@spaceUp.{0,0}) 1 :=
  supplied (useKit link00 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link01 : exchange.{0,1} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,1} ∈ strata from by
    iterate 3 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted01 : Source (@takeUp.{0,1}) 1 :=
  supplied (useKit link01 (by exact List.mem_cons_self))

theorem shift01 : Source (@spaceUp.{0,1}) 1 :=
  supplied (useKit link01 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link02 : exchange.{0,2} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,2} ∈ strata from by
    iterate 4 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted02 : Source (@takeUp.{0,2}) 1 :=
  supplied (useKit link02 (by exact List.mem_cons_self))

theorem shift02 : Source (@spaceUp.{0,2}) 1 :=
  supplied (useKit link02 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link03 : exchange.{0,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{0,3} ∈ strata from by
    iterate 5 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted03 : Source (@takeUp.{0,3}) 1 :=
  supplied (useKit link03 (by exact List.mem_cons_self))

theorem shift03 : Source (@spaceUp.{0,3}) 1 :=
  supplied (useKit link03 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem native1 : layer.{1} ∈ recipes :=
  List.mem_append_right _ (show layer.{1} ∈ strata from by
    iterate 10 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem ground1 : Domain (Type 1) 1 :=
  stocked (useKit native1 (by exact List.mem_cons_self))

theorem samples1 : Domain Sample.{1} 1 :=
  stocked (useKit native1 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem design1 : Source (fun t : Sample.{1} => t.1) 1 :=
  supplied (useKit native1 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem duo1 : Source (@Prod.{1,1}) 1 :=
  supplied (useKit native1 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem mapsTo1 : Source (fun A B : (Type 1) => (A → B)) 1 :=
  supplied (useKit native1 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem array1 : Source (@List.{1}) 1 :=
  supplied (useKit native1 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem combine1 : Source (@combine.{1}) 1 :=
  supplied (useKit native1 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem constant1 : Source (@constant.{1}) 1 :=
  supplied (useKit native1 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem seriesOf1 : Source (@seriesOf.{1}) 1 :=
  supplied (useKit native1 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem pushInto1 : Source (@pushInto.{1}) 1 :=
  supplied (useKit native1 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem applyAt1 : Source (@applyAt.{1}) 1 :=
  supplied (useKit native1 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung1 : climb.{1} ∈ recipes :=
  List.mem_append_right _ (show climb.{1} ∈ strata from by
    iterate 11 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem case1 : Source (@caseUp.{1}) 1 :=
  supplied (useKit rung1 (by exact List.mem_cons_self))

theorem label1 : Source (@labelUp.{1}) 1 :=
  supplied (useKit rung1 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem level1 : Source (Type 1) 1 :=
  supplied (useKit rung1 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem sample1 : Source Sample.{1} 1 :=
  supplied (useKit rung1 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link11 : exchange.{1,1} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,1} ∈ strata from by
    iterate 12 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted11 : Source (@takeUp.{1,1}) 1 :=
  supplied (useKit link11 (by exact List.mem_cons_self))

theorem shift11 : Source (@spaceUp.{1,1}) 1 :=
  supplied (useKit link11 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link12 : exchange.{1,2} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,2} ∈ strata from by
    iterate 13 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted12 : Source (@takeUp.{1,2}) 1 :=
  supplied (useKit link12 (by exact List.mem_cons_self))

theorem shift12 : Source (@spaceUp.{1,2}) 1 :=
  supplied (useKit link12 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link13 : exchange.{1,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,3} ∈ strata from by
    iterate 14 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted13 : Source (@takeUp.{1,3}) 1 :=
  supplied (useKit link13 (by exact List.mem_cons_self))

theorem shift13 : Source (@spaceUp.{1,3}) 1 :=
  supplied (useKit link13 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link14 : exchange.{1,4} ∈ recipes :=
  List.mem_append_right _ (show exchange.{1,4} ∈ strata from by
    iterate 15 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted14 : Source (@takeUp.{1,4}) 1 :=
  supplied (useKit link14 (by exact List.mem_cons_self))

theorem native2 : layer.{2} ∈ recipes :=
  List.mem_append_right _ (show layer.{2} ∈ strata from by
    iterate 19 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem ground2 : Domain (Type 2) 1 :=
  stocked (useKit native2 (by exact List.mem_cons_self))

theorem samples2 : Domain Sample.{2} 1 :=
  stocked (useKit native2 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem design2 : Source (fun t : Sample.{2} => t.1) 1 :=
  supplied (useKit native2 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem duo2 : Source (@Prod.{2,2}) 1 :=
  supplied (useKit native2 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem mapsTo2 : Source (fun A B : (Type 2) => (A → B)) 1 :=
  supplied (useKit native2 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem array2 : Source (@List.{2}) 1 :=
  supplied (useKit native2 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem combine2 : Source (@combine.{2}) 1 :=
  supplied (useKit native2 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem constant2 : Source (@constant.{2}) 1 :=
  supplied (useKit native2 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem seriesOf2 : Source (@seriesOf.{2}) 1 :=
  supplied (useKit native2 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem pushInto2 : Source (@pushInto.{2}) 1 :=
  supplied (useKit native2 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem applyAt2 : Source (@applyAt.{2}) 1 :=
  supplied (useKit native2 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung2 : climb.{2} ∈ recipes :=
  List.mem_append_right _ (show climb.{2} ∈ strata from by
    iterate 20 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem case2 : Source (@caseUp.{2}) 1 :=
  supplied (useKit rung2 (by exact List.mem_cons_self))

theorem label2 : Source (@labelUp.{2}) 1 :=
  supplied (useKit rung2 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem level2 : Source (Type 2) 1 :=
  supplied (useKit rung2 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem sample2 : Source Sample.{2} 1 :=
  supplied (useKit rung2 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link22 : exchange.{2,2} ∈ recipes :=
  List.mem_append_right _ (show exchange.{2,2} ∈ strata from by
    iterate 21 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted22 : Source (@takeUp.{2,2}) 1 :=
  supplied (useKit link22 (by exact List.mem_cons_self))

theorem shift22 : Source (@spaceUp.{2,2}) 1 :=
  supplied (useKit link22 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link23 : exchange.{2,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{2,3} ∈ strata from by
    iterate 22 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted23 : Source (@takeUp.{2,3}) 1 :=
  supplied (useKit link23 (by exact List.mem_cons_self))

theorem shift23 : Source (@spaceUp.{2,3}) 1 :=
  supplied (useKit link23 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link24 : exchange.{2,4} ∈ recipes :=
  List.mem_append_right _ (show exchange.{2,4} ∈ strata from by
    iterate 23 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted24 : Source (@takeUp.{2,4}) 1 :=
  supplied (useKit link24 (by exact List.mem_cons_self))

theorem native3 : layer.{3} ∈ recipes :=
  List.mem_append_right _ (show layer.{3} ∈ strata from by
    iterate 27 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem ground3 : Domain (Type 3) 1 :=
  stocked (useKit native3 (by exact List.mem_cons_self))

theorem samples3 : Domain Sample.{3} 1 :=
  stocked (useKit native3 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem design3 : Source (fun t : Sample.{3} => t.1) 1 :=
  supplied (useKit native3 (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem duo3 : Source (@Prod.{3,3}) 1 :=
  supplied (useKit native3 (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem mapsTo3 : Source (fun A B : (Type 3) => (A → B)) 1 :=
  supplied (useKit native3 (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem array3 : Source (@List.{3}) 1 :=
  supplied (useKit native3 (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem combine3 : Source (@combine.{3}) 1 :=
  supplied (useKit native3 (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem constant3 : Source (@constant.{3}) 1 :=
  supplied (useKit native3 (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem seriesOf3 : Source (@seriesOf.{3}) 1 :=
  supplied (useKit native3 (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem pushInto3 : Source (@pushInto.{3}) 1 :=
  supplied (useKit native3 (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem applyAt3 : Source (@applyAt.{3}) 1 :=
  supplied (useKit native3 (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem rung3 : climb.{3} ∈ recipes :=
  List.mem_append_right _ (show climb.{3} ∈ strata from by
    iterate 28 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem case3 : Source (@caseUp.{3}) 1 :=
  supplied (useKit rung3 (by exact List.mem_cons_self))

theorem label3 : Source (@labelUp.{3}) 1 :=
  supplied (useKit rung3 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link33 : exchange.{3,3} ∈ recipes :=
  List.mem_append_right _ (show exchange.{3,3} ∈ strata from by
    iterate 29 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted33 : Source (@takeUp.{3,3}) 1 :=
  supplied (useKit link33 (by exact List.mem_cons_self))

theorem shift33 : Source (@spaceUp.{3,3}) 1 :=
  supplied (useKit link33 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))

theorem link34 : exchange.{3,4} ∈ recipes :=
  List.mem_append_right _ (show exchange.{3,4} ∈ strata from by
    iterate 30 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem lifted34 : Source (@takeUp.{3,4}) 1 :=
  supplied (useKit link34 (by exact List.mem_cons_self))

theorem native4 : layer.{4} ∈ recipes :=
  List.mem_append_right _ (show layer.{4} ∈ strata from by
    iterate 34 apply List.mem_cons_of_mem
    exact List.mem_cons_self)

theorem samples4 : Domain Sample.{4} 1 :=
  stocked (useKit native4 (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self))
end
end Fusion.Bridge

/- FusionConnectors -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe u

abbrev Contents.{v} := Sample.{v} × Type v × Sample.{v} × Sample.{v} × Type v

def valid (v : Contents.{u}) :=
  v.2.2.1.1 = (v.1.1 → v.2.1) ∧ v.2.2.2.1.1 = List v.1.1

def dataOf (s : Socket.{u}) : Contents.{u} :=
  (s.current,s.link.1,vial s.link.2,vial s.memory,s.free)

def tagged (s : Socket.{u}) : Subtype valid.{u} := ⟨dataOf s,rfl,rfl⟩

def unpack (x : Subtype valid.{u}) : Socket.{u} :=
  ⟨x.val.1,⟨x.val.2.1,cast x.property.1 x.val.2.2.1.2⟩,
    cast x.property.2 x.val.2.2.2.1.2,x.val.2.2.2.2⟩

theorem data_roundtrip (x : Subtype valid.{u}) : tagged (unpack x) = x := by
  rcases x with ⟨⟨a,b,⟨f,g⟩,⟨l,m⟩,v⟩,p,q⟩
  change f = (a.1 → b) at p
  change l = List a.1 at q
  subst f
  subst l
  rfl

instance socketStorage [Vessel (Type u)] [Vessel Sample.{u}] : Vessel Socket.{u} :=
  vesselOf tagged unpack (fun _ => rfl) data_roundtrip

theorem extracted (x : Socket.{u}) :
    applyAt (dataOf x).1 (dataOf x).2.2.1 (dataOf x).2.1 =
      box (x.link.2 x.current.2) := by
  unfold applyAt
  rw [dite_eq_left (by rfl)]
  rfl

theorem prefixed (x : Socket.{u}) :
    pushInto (dataOf x).1 (dataOf x).2.2.2.1 =
      box (x.current.2 :: x.memory) := by
  unfold pushInto
  rw [dite_eq_left (by rfl)]
  rfl

def identityTest (V : Type u) (f : Sample.{u}) :=
  f.1 = (V → V) ∧ ∀ x : Sample.{u}, x.1 = V → applyAt x f V = x

theorem identityOnly (V : Type u) (f : Sample.{u}) :
    identityTest V f ↔ f = vial (@id V) := by
  constructor
  · rcases f with ⟨W,g⟩
    rintro ⟨e,h⟩
    change W = (V → V) at e
    subst W
    suffices d : g = id by rw [d];rfl
    funext x
    have a := h (vial x) rfl
    rw [applyAt,dite_eq_left (by rfl)] at a
    change (Sigma.mk V (g x) : Sample.{u}) = ⟨V,x⟩ at a
    exact eq_of_heq (Sigma.mk.inj a).2
  rintro rfl
  refine ⟨rfl,?_⟩
  rintro ⟨W,x⟩ e
  change W = V at e
  subst W
  rw [applyAt,dite_eq_left (by rfl)]
  rfl

theorem marks : Domain Mark 2 := Domain.num.prod samples4

theorem messages : Domain Message 5 := msgType marks

abbrev Connectors := Message × Nat × Socket.{0} × Socket.{1} × Socket.{2} × Socket.{3}

def pins (u : UnitPort) : Connectors :=
  (u.message,u.counter,u.low,u.middle,u.high,u.top)

instance : Vessel UnitPort :=
  vesselOf pins (fun (m,n,l,d,h,t) => ⟨m,n,l,d,h,t⟩) (fun _ => rfl) (fun _ => rfl)

abbrev Endpoints := (Nat → Message) × (Nat → UnitPort)

def ends (x : Site) : Endpoints := (x.channel,x.circuit)

instance : Vessel Site :=
  vesselOf ends (fun (c,f) => ⟨c,f⟩) (fun _ => rfl) (fun _ => rfl)
end
end Fusion.Bridge

/- FusionInstruments -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
section
universe u
variable [Vessel (Type u)] [Vessel Sample.{u}]

structure Kit : Prop where
  level : Domain (Type u) 1
  token : Domain Sample.{u} 1
  tag : Source (fun t : Sample.{u} => t.1) 1
  prod : Source (@Prod.{u,u}) 1
  arrow : Source (fun A B : Type u => (A → B)) 1
  list : Source (@List.{u}) 1
  tuple : Source (@combine.{u}) 1
  fix : Source (@constant.{u}) 1
  empty : Source (@seriesOf.{u}) 1
  extend : Source (@pushInto.{u}) 1
  act : Source (@applyAt.{u}) 1
namespace Kit
variable (b : Kit.{u})
include b

theorem data : Domain Contents.{u} 5 :=
  b.token.prod (b.level.prod (b.token.prod (b.token.prod b.level)))

theorem ok : Source valid.{u} 50 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Sample.{u} × ((Type u) × (Sample.{u} × (Sample.{u} × (Type u)))))
  have r2 := here s (Sample.{u} × ((Type u) × (Sample.{u} × (Sample.{u} × (Type u)))))
  have d3 := b.token.prod b.level
  have d4 := b.token.prod d3
  have d5 := b.level.prod d4
  have r6 := r2.snd b.token d5
  have r7 := r6.snd b.level d4
  have r8 := r7.fst b.token d3
  have r9 := (b.tag).use s1
  have r10 := r9.ap r8 b.level
  have r11 := r2.fst b.token d5
  have r12 := r9.ap r11 b.level
  have r13 := r6.fst b.level d4
  have r14 := (b.arrow).use s1
  have d15 := b.level.fn b.level
  have r16 := r14.ap r12 d15
  have r17 := r16.ap r13 b.level
  have r18 := r10.test r17
  have r19 := r7.snd b.token d3
  have r20 := r19.fst b.token b.level
  have r21 := r9.ap r20 b.level
  have r22 := (b.list).use s1
  have r23 := r22.ap r12 b.level
  have r24 := r21.test r23
  have r25 := r18.both r24
  have d26 := b.token.prod d5
  have r27 := d26.lam Domain.logic r25
  exact r27.weaken (by decide)

theorem socket : Domain Socket.{u} 51 := (b.data.subtype b.ok).new rfl

theorem contents : Source (@dataOf.{u}) 60 := by
  intro α β
  let s := openLab α β
  have x : Hit (push s Socket.{u}) (fun i => tagged i.2) 1 :=
    repack (here s Socket.{u}) (fun _ => rfl)
  exact (b.socket.lam b.data (x.val b.data b.ok)).weaken (by decide)

theorem ident : Source (fun V : Type u => vial (@id V)) 90 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Type u)
  have r2 := here s (Type u)
  let s3 := push s1 Sample.{u}
  have r4 := here s1 Sample.{u}
  have r5 := (b.tag).use s3
  have r6 := r5.ap r4 b.level
  have r7 := (b.arrow).use s3
  have r8 := r2.under Sample.{u}
  have d9 := b.level.fn b.level
  have r10 := r7.ap r8 d9
  have r11 := r10.ap r8 b.level
  have r12 := r6.test r11
  let s13 := push s3 Sample.{u}
  have r14 := here s3 Sample.{u}
  have r15 := (b.tag).use s13
  have r16 := r15.ap r14 b.level
  have r17 := r8.under Sample.{u}
  have r18 := r16.test r17
  have r19 := (b.act).use s13
  have d20 := b.level.fn b.token
  have d21 := b.token.fn d20
  have r22 := r19.ap r14 d21
  have r23 := r4.under Sample.{u}
  have r24 := r22.ap r23 d20
  have r25 := r24.ap r17 b.token
  have r26 := r25.test r14
  have r27 := r18.imp r26
  have r28 := b.token.all r27
  have r29 := r12.both r28
  have r30 := b.token.solve r29 (out:=fun i => vial (@id i.2)) (fun i => identityOnly i.2)
  have r31 := b.level.lam b.token r30
  exact r31.weaken (by decide)

theorem closed {x : Socket.{u}} {k} (h : Source (dataOf x) k) :
    Source x (max 50 k+1) := by
  intro α β
  have z : Hit (openLab α β) (fun _ => (tagged x).val) k := h α β
  have y := Hit.wrap (s:=openLab α β) (pred:=valid.{u}) (x:=fun _ => tagged x) z b.ok
  exact repack y fun _ => rfl

theorem origin (base : Source (vial (ULift.up.{u} 0)) 10) :
    Source vacant.{u} 150 := by
  have v := (b.tag.ap base b.level)
  have g := b.ident.ap v b.token
  have l := b.empty.ap v b.token
  have f : Source (dataOf vacant.{u}) 140 := by
    intro α β
    exact ((base α β).pair ((v α β).pair ((g α β).pair
      ((l α β).pair (v α β))))).weaken (by decide)
  exact (b.closed f).weaken (by decide)
end Kit
end

theorem lab0 : Kit.{0} :=
  Kit.mk.{0} ground0 samples0 design0 duo0 mapsTo0 array0 combine0 constant0 seriesOf0 pushInto0 applyAt0

theorem sockets0 : Domain Socket.{0} 51 := lab0.socket

theorem lab1 : Kit.{1} :=
  Kit.mk.{1} ground1 samples1 design1 duo1 mapsTo1 array1 combine1 constant1 seriesOf1 pushInto1 applyAt1

theorem sockets1 : Domain Socket.{1} 51 := lab1.socket

theorem lab2 : Kit.{2} :=
  Kit.mk.{2} ground2 samples2 design2 duo2 mapsTo2 array2 combine2 constant2 seriesOf2 pushInto2 applyAt2

theorem sockets2 : Domain Socket.{2} 51 := lab2.socket

theorem lab3 : Kit.{3} :=
  Kit.mk.{3} ground3 samples3 design3 duo3 mapsTo3 array3 combine3 constant3 seriesOf3 pushInto3 applyAt3

theorem sockets3 : Domain Socket.{3} 51 := lab3.socket
end
end Fusion.Bridge

/- FusionCombinations -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem plusMax (a b c : Nat) : a + max b c = max (a+b) (a+c) := by
  rw [Nat.add_comm,maxPlus,Nat.add_comm _ a,Nat.add_comm c a]

theorem pairings {A : Type _} {B : Type _} [Vessel A] [Vessel B] {k l} (da : Domain A k) (db : Domain B l) : Source (@Canopy.cross A B) (k+l+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s (List A)
  have r2 := here s (List A)
  let s3 := push s1 (List B)
  have r4 := here s1 (List B)
  let s5 := push s3 A
  have r6 := here s3 A
  have r8 := here s5 B
  have r9 := r6.under B
  have r10 := r9.pair r8
  have d11 := da.prod db
  have r12 := db.lam d11 r10
  have r13 := (db.map d11).use s5
  have d14 := db.list
  have d15 := d11.list
  have d16 := d14.fn d15
  have r17 := r13.ap r12 d16
  have r18 := r4.under A
  have r19 := r17.ap r18 d15
  have r20 := da.lam d15 r19
  have r21 := (da.flatMap d11).use s3
  have d22 := da.list
  have d23 := d22.fn d15
  have r24 := r21.ap r20 d23
  have r25 := r2.under (List B)
  have r26 := r24.ap r25 d15
  have r27 := d14.lam d15 r26
  have r28 := d22.lam d16 r27
  exact r28.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem combined {A : Type _} {B : Type _} [Vessel A] [Vessel B] {k l} (da : Domain A k) (db : Domain B l) : Source (@combinations A B) (2*(k+l)+300) := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (A → (A → B)))
  have r2 := here s (List (A → (A → B)))
  let s3 := push s1 (B → (B → B))
  have r4 := here s1 (B → (B → B))
  have d5 := da.fn db
  have d6 := da.fn d5
  have r7 := (pairings d6 d6).use s3
  have r8 := r2.under (B → (B → B))
  have d9 := d6.list
  have d10 := d6.prod d6
  have d11 := d10.list
  have d12 := d9.fn d11
  have r13 := r7.ap r8 d12
  have r14 := r13.ap r8 d11
  let s15 := push s3 ((A → (A → B)) × (A → (A → B)))
  have r16 := here s3 ((A → (A → B)) × (A → (A → B)))
  let s17 := push s15 A
  have r18 := here s15 A
  have r20 := here s17 A
  have r21 := r16.under A
  have r22 := r21.under A
  have r23 := r22.fst d6 d6
  have r24 := r18.under A
  have r25 := r23.ap r24 d5
  have r26 := r25.ap r20 db
  have r27 := r22.snd d6 d6
  have r28 := r27.ap r24 d5
  have r29 := r28.ap r20 db
  have r30 := r4.under ((A → (A → B)) × (A → (A → B)))
  have r31 := r30.under A
  have r32 := r31.under A
  have d33 := db.fn db
  have r34 := r32.ap r26 d33
  have r35 := r34.ap r29 db
  have r36 := da.lam db r35
  have r37 := da.lam d5 r36
  have r38 := d10.lam d6 r37
  have r39 := (d10.map d6).use s3
  have d40 := d11.fn d9
  have r41 := r39.ap r38 d40
  have r42 := r41.ap r14 d9
  have r43 := r27.ap r20 d5
  have r44 := r43.ap r24 db
  have r45 := r34.ap r44 db
  have r46 := da.lam db r45
  have r47 := da.lam d5 r46
  have r48 := d10.lam d6 r47
  have r49 := r39.ap r48 d40
  have r50 := r49.ap r14 d9
  have r51 := (d6.append).use s3
  have d52 := d9.fn d9
  have r53 := r51.ap r42 d52
  have r54 := r53.ap r50 d9
  have d55 := db.fn d33
  have r56 := d55.lam d9 r54
  have d57 := d55.fn d9
  have r58 := d9.lam d57 r56
  exact r58.weaken (by simp only [maxPlus,plusMax,Nat.max_le];omega)
end
end Fusion.Bridge

/- FusionSensors -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe u
namespace Kit
variable [Vessel (Type u)] [Vessel Sample.{u}] (b : Kit.{u})
include b

theorem readCurrent : Source (fun x : Socket.{u} => box (x.link.2 x.current.2)) 120 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  have r3 := (b.contents).use s1
  have d4 := b.token.prod b.level
  have d5 := b.token.prod d4
  have d6 := b.level.prod d5
  have d7 := b.token.prod d6
  have r8 := r3.ap r2 d7
  have r9 := r8.fst b.token d6
  have r10 := r8.snd b.token d6
  have r11 := r10.snd b.level d5
  have r12 := r11.fst b.token d4
  have r13 := r10.fst b.level d5
  have r14 := (b.act).use s1
  have d15 := b.level.fn b.token
  have d16 := b.token.fn d15
  have r17 := r14.ap r9 d16
  have r18 := r17.ap r12 d15
  have r19 := r18.ap r13 b.token
  have r20 := b.socket.lam b.token r19
  refine Hit.weaken (Hit.eqn r20 ?_) (by decide)
  intro _;funext x;exact extracted x

theorem readMemory : Source (fun x : Socket.{u} => box (x.current.2 :: x.memory)) 120 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  have r3 := (b.contents).use s1
  have d4 := b.token.prod b.level
  have d5 := b.token.prod d4
  have d6 := b.level.prod d5
  have d7 := b.token.prod d6
  have r8 := r3.ap r2 d7
  have r9 := r8.fst b.token d6
  have r10 := r8.snd b.token d6
  have r11 := r10.snd b.level d5
  have r12 := r11.snd b.token d4
  have r13 := r12.fst b.token b.level
  have r14 := (b.extend).use s1
  have d15 := b.token.fn b.token
  have r16 := r14.ap r9 d15
  have r17 := r16.ap r13 b.token
  have r18 := b.socket.lam b.token r17
  refine Hit.weaken (Hit.eqn r18 ?_) (by decide)
  intro _;funext x;exact prefixed x

theorem one : Source singles.{u} 200 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  let s3 := push s1 Socket.{u}
  have r5 := (b.contents).use s3
  have r6 := r2.under Socket.{u}
  have d7 := b.token.prod b.level
  have d8 := b.token.prod d7
  have d9 := b.level.prod d8
  have d10 := b.token.prod d9
  have r11 := r5.ap r6 d10
  have r12 := r11.fst b.token d9
  have r13 := b.socket.lam b.token r12
  have d14 := b.socket.fn b.token
  have r15 := b.socket.lam d14 r13
  have r16 := (b.readCurrent).use s3
  have r17 := r16.ap r6 b.token
  have r18 := b.socket.lam b.token r17
  have r19 := b.socket.lam d14 r18
  have r20 := r11.snd b.token d9
  have r21 := r20.snd b.level d8
  have r22 := r21.fst b.token d7
  have r23 := b.socket.lam b.token r22
  have r24 := b.socket.lam d14 r23
  have r25 := r21.snd b.token d7
  have r26 := r25.fst b.token b.level
  have r27 := b.socket.lam b.token r26
  have r28 := b.socket.lam d14 r27
  have r29 := (b.readMemory).use s3
  have r30 := r29.ap r6 b.token
  have r31 := b.socket.lam b.token r30
  have r32 := b.socket.lam d14 r31
  have r33 := r25.snd b.token b.level
  have r34 := (b.empty).use s3
  have r35 := r34.ap r33 b.token
  have r36 := b.socket.lam b.token r35
  have r37 := b.socket.lam d14 r36
  have r38 := (b.fix).use s3
  have r39 := r38.ap r12 b.token
  have r40 := b.socket.lam b.token r39
  have r41 := b.socket.lam d14 r40
  have d42 := b.socket.fn d14
  have r43 := (d42.emptyList).use s
  have r44 := r41.cons r43
  have r45 := r37.cons r44
  have r46 := r32.cons r45
  have r47 := r28.cons r46
  have r48 := r24.cons r47
  have r49 := r19.cons r48
  have r50 := r15.cons r49
  exact r50.weaken (by decide)

theorem wires : Source channels.{u} 120 := by
  intro α β
  let s := openLab α β
  let s1 := push s Socket.{u}
  have r2 := here s Socket.{u}
  let s3 := push s1 Socket.{u}
  have r5 := (b.contents).use s3
  have r6 := r2.under Socket.{u}
  have d7 := b.token.prod b.level
  have d8 := b.token.prod d7
  have d9 := b.level.prod d8
  have d10 := b.token.prod d9
  have r11 := r5.ap r6 d10
  have r12 := r11.fst b.token d9
  have r13 := (b.tag).use s3
  have r14 := r13.ap r12 b.level
  have r15 := b.socket.lam b.level r14
  have d16 := b.socket.fn b.level
  have r17 := b.socket.lam d16 r15
  have r18 := r11.snd b.token d9
  have r19 := r18.fst b.level d8
  have r20 := b.socket.lam b.level r19
  have r21 := b.socket.lam d16 r20
  have r22 := r18.snd b.level d8
  have r23 := r22.snd b.token d7
  have r24 := r23.snd b.token b.level
  have r25 := b.socket.lam b.level r24
  have r26 := b.socket.lam d16 r25
  have d27 := b.socket.fn d16
  have r28 := (d27.emptyList).use s
  have r29 := r26.cons r28
  have r30 := r21.cons r29
  have r31 := r17.cons r30
  exact r31.weaken (by decide)

theorem views : Source readings.{u} 600 := by
  intro α β
  let s := openLab α β
  have r1 := (b.one).use s
  have r2 := (b.tuple).use s
  have r3 := (combined b.socket b.token).use s
  have d4 := b.token.fn b.token
  have d5 := b.token.fn d4
  have d6 := b.socket.fn b.token
  have d7 := b.socket.fn d6
  have d8 := d7.list
  have d9 := d5.fn d8
  have r10 := r3.ap r1 d9
  have r11 := r10.ap r2 d8
  have r12 := (d7.append).use s
  have d13 := d8.fn d8
  have r14 := r12.ap r1 d13
  have r15 := r14.ap r11 d8
  exact r15.weaken (by decide)

theorem kinds : Source spaces.{u} 600 := by
  intro α β
  let s := openLab α β
  have r1 := (b.wires).use s
  let s2 := push s (Socket.{u} → (Socket.{u} → (Type u)))
  have r3 := here s (Socket.{u} → (Socket.{u} → (Type u)))
  let s4 := push s2 Socket.{u}
  have r5 := here s2 Socket.{u}
  let s6 := push s4 Socket.{u}
  have r7 := here s4 Socket.{u}
  have r8 := r3.under Socket.{u}
  have r9 := r8.under Socket.{u}
  have r10 := r5.under Socket.{u}
  have d11 := b.socket.fn b.level
  have r12 := r9.ap r10 d11
  have r13 := r12.ap r7 b.level
  have r14 := (b.list).use s6
  have r15 := r14.ap r13 b.level
  have r16 := b.socket.lam b.level r15
  have r17 := b.socket.lam d11 r16
  have d18 := b.socket.fn d11
  have r19 := d18.lam d18 r17
  have r20 := (d18.map d18).use s
  have d21 := d18.list
  have d22 := d21.fn d21
  have r23 := r20.ap r19 d22
  have r24 := r23.ap r1 d21
  have r25 := (b.prod).use s
  have r26 := (combined b.socket b.level).use s
  have d27 := b.level.fn b.level
  have d28 := b.level.fn d27
  have d29 := d28.fn d21
  have r30 := r26.ap r1 d29
  have r31 := r30.ap r25 d21
  have r32 := (b.arrow).use s
  have r33 := r30.ap r32 d21
  have r34 := (d18.append).use s
  have r35 := r34.ap r1 d22
  have r36 := r35.ap r24 d21
  have r37 := r34.ap r36 d22
  have r38 := r37.ap r31 d21
  have r39 := r34.ap r38 d22
  have r40 := r39.ap r33 d21
  exact r40.weaken (by decide)
end Kit
end
end Fusion.Bridge

/- FusionDocks -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem connectors : Domain Connectors 56 := by
  have u := messages.prod (Domain.num.prod (sockets0.prod (sockets1.prod (sockets2.prod sockets3))))
  exact u.weaken (n:=56) (by decide)

theorem ports : Domain UnitPort 56 := connectors.new rfl

theorem endpoints : Domain Endpoints 58 := by
  have u := (Domain.num.fn messages).prod (Domain.num.fn ports)
  exact u.weaken (n:=58) (by decide)

theorem site : Domain Site 58 := endpoints.new rfl

theorem readPins : Source pins 60 := by
  intro α β
  exact (ports.lam connectors (repack (here (openLab α β) UnitPort)
    (g:=fun i => pins i.2) fun _ => rfl)).weaken (n:=60) (by decide)

theorem readEnds : Source ends 64 := by
  intro α β
  exact (site.lam endpoints (repack (here (openLab α β) Site)
    (g:=fun i => ends i.2) fun _ => rfl)).weaken (n:=64) (by decide)

theorem lifted44 : Source (@takeUp.{4,4}) 1 :=
  supplied (useKit (show exchange.{4,4} ∈ recipes from
    List.mem_append_right _ (show exchange.{4,4} ∈ strata from by
      iterate 36 apply List.mem_cons_of_mem
      exact List.mem_cons_self)) List.mem_cons_self)

theorem wire0 : Source wire₀ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{0}
  have r2 := here s Sample.{0}
  have r3 := (Fusion.number 0).use s1
  have v := (case0.use s1).ap r2 samples1
  have r4 := lifted14.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples0.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire1 : Source wire₁ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{1}
  have r2 := here s Sample.{1}
  have r3 := (Fusion.number 1).use s1
  have v := (case1.use s1).ap r2 samples2
  have r4 := lifted24.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples1.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire2 : Source wire₂ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{2}
  have r2 := here s Sample.{2}
  have r3 := (Fusion.number 2).use s1
  have v := (case2.use s1).ap r2 samples3
  have r4 := lifted34.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples2.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire3 : Source wire₃ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{3}
  have r2 := here s Sample.{3}
  have r3 := (Fusion.number 3).use s1
  have v := (case3.use s1).ap r2 samples4
  have r4 := lifted44.use s1
  have r5 := r4.ap v samples4
  have r6 := r3.pair r5
  have r7 := (mail marks).use s1
  have r8 := r7.ap r6 messages
  have r9 := samples3.lam messages r8
  exact r9.weaken (n:=40) (by decide)

theorem wire4 : Source wire₄ 40 := by
  intro α β
  let s := openLab α β
  let s1 := push s Sample.{4}
  have r2 := here s Sample.{4}
  have r3 := (Fusion.number 4).use s1
  have r4 := r3.pair r2
  have r5 := (mail marks).use s1
  have r6 := r5.ap r4 messages
  have r7 := samples4.lam messages r6
  exact r7.weaken (n:=40) (by decide)

theorem numbered : Source Canopy.number 80 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (supplied in6_5).use s1
  have r4 := r3.ap r2 samples0
  have r5 := wire0.use s1
  have r6 := r5.ap r4 messages
  have r7 := Domain.num.lam messages r6
  exact r7.weaken (n:=80) (by decide)

theorem empty0 : Source vacant.{0} 150 :=
  lab0.origin (((lifted00.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples0)).weaken (by decide))

theorem empty1 : Source vacant.{1} 150 :=
  lab1.origin (((lifted01.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples1)).weaken (by decide))

theorem empty2 : Source vacant.{2} 150 :=
  lab2.origin (((lifted02.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples2)).weaken (by decide))

theorem empty3 : Source vacant.{3} 150 :=
  lab3.origin (((lifted03.ap ((supplied in6_5).ap (Fusion.number 0) samples0) samples3)).weaken (by decide))

theorem dock : Source (pins rest) 200 := by
  intro α β
  let s := openLab α β
  have r1 := (Fusion.number 0).use s
  have r2 := numbered.use s
  have r3 := r2.ap r1 messages
  have r4 := empty0.use s
  have r5 := empty1.use s
  have r6 := empty2.use s
  have r7 := empty3.use s
  have r8 := r6.pair r7
  have r9 := r5.pair r8
  have r10 := r4.pair r9
  have r11 := r1.pair r10
  have r12 := r3.pair r11
  exact r12.weaken (n:=200) (by decide)

theorem parked : Source rest 200 := dock.relabel rfl

theorem located : Source (fun n => ends (station n)) 260 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r5 := numbered.use s3
  have r6 := r2.under Nat
  have r7 := r5.ap r6 messages
  have r8 := Domain.num.lam messages r7
  have r9 := parked.use s3
  have r10 := Domain.num.lam ports r9
  have r11 := r8.pair r10
  have d12 := Domain.num.fn messages
  have d13 := Domain.num.fn ports
  have d14 := d12.prod d13
  have r15 := Domain.num.lam d14 r11
  exact r15.weaken (n:=260) (by decide)

theorem stationReady : Source station 260 := located.relabel rfl
end
end Fusion.Bridge

/- FusionReading -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe u

def readBoth (f : Sample.{u} → Message) (g : Type u → Message) :
    List (Sensor Socket.{u} Message) :=
  (spaces.map fun r x y => g (r x y)) ++
  (readings.map fun r x y => f (r x y))

def readAll (f : Sample.{u} → Message) (g : Type u → Message)
    (h : Sample.{u} → Message) : List (Sensor Socket.{u} Message) :=
  (readings.map fun r x y => f (r x y)) ++
  (spaces.map fun r x y => g (r x y)) ++
  (readings.map fun r x y => h (r x y))
namespace Kit
variable [Vessel (Type u)] [Vessel Sample.{u}] (b : Kit.{u})
include b

theorem refineBoth : Source (@readBoth.{u}) 750 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Sample.{u} → Message)
  have r2 := here s (Sample.{u} → Message)
  let s3 := push s1 ((Type u) → Message)
  have r4 := here s1 ((Type u) → Message)
  let s5 := push s3 (Socket.{u} → (Socket.{u} → (Type u)))
  have r6 := here s3 (Socket.{u} → (Socket.{u} → (Type u)))
  let s7 := push s5 Socket.{u}
  have r8 := here s5 Socket.{u}
  have r10 := here s7 Socket.{u}
  have r11 := r6.under Socket.{u}
  have r12 := r11.under Socket.{u}
  have r13 := r8.under Socket.{u}
  have d14 := b.socket.fn b.level
  have r15 := r12.ap r13 d14
  have r16 := r15.ap r10 b.level
  have r17 := r4.under (Socket.{u} → (Socket.{u} → (Type u)))
  have r18 := r17.under Socket.{u}
  have r19 := r18.under Socket.{u}
  have r20 := r19.ap r16 messages
  have r21 := b.socket.lam messages r20
  have d22 := b.socket.fn messages
  have r23 := b.socket.lam d22 r21
  have d24 := b.socket.fn d14
  have d25 := b.socket.fn d22
  have r26 := d24.lam d25 r23
  have r27 := (b.kinds).use s3
  have r28 := (d24.map d25).use s3
  have d29 := d24.list
  have d30 := d25.list
  have d31 := d29.fn d30
  have r32 := r28.ap r26 d31
  have r33 := r32.ap r27 d30
  let s34 := push s3 (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r35 := here s3 (Socket.{u} → (Socket.{u} → Sample.{u}))
  let s36 := push s34 Socket.{u}
  have r37 := here s34 Socket.{u}
  have r39 := here s36 Socket.{u}
  have r40 := r35.under Socket.{u}
  have r41 := r40.under Socket.{u}
  have r42 := r37.under Socket.{u}
  have d43 := b.socket.fn b.token
  have r44 := r41.ap r42 d43
  have r45 := r44.ap r39 b.token
  have r46 := r2.under ((Type u) → Message)
  have r47 := r46.under (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r48 := r47.under Socket.{u}
  have r49 := r48.under Socket.{u}
  have r50 := r49.ap r45 messages
  have r51 := b.socket.lam messages r50
  have r52 := b.socket.lam d22 r51
  have d53 := b.socket.fn d43
  have r54 := d53.lam d25 r52
  have r55 := (b.views).use s3
  have r56 := (d53.map d25).use s3
  have d57 := d53.list
  have d58 := d57.fn d30
  have r59 := r56.ap r54 d58
  have r60 := r59.ap r55 d30
  have r61 := (d25.append).use s3
  have d62 := d30.fn d30
  have r63 := r61.ap r33 d62
  have r64 := r63.ap r60 d30
  have d65 := b.level.fn messages
  have r66 := d65.lam d30 r64
  have d67 := b.token.fn messages
  have d68 := d65.fn d30
  have r69 := d67.lam d68 r66
  exact r69.weaken (n:=750) (by decide)

theorem refineAll : Source (@readAll.{u}) 750 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Sample.{u} → Message)
  have r2 := here s (Sample.{u} → Message)
  let s3 := push s1 ((Type u) → Message)
  have r4 := here s1 ((Type u) → Message)
  let s5 := push s3 (Sample.{u} → Message)
  have r6 := here s3 (Sample.{u} → Message)
  let s7 := push s5 (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r8 := here s5 (Socket.{u} → (Socket.{u} → Sample.{u}))
  let s9 := push s7 Socket.{u}
  have r10 := here s7 Socket.{u}
  have r12 := here s9 Socket.{u}
  have r13 := r8.under Socket.{u}
  have r14 := r13.under Socket.{u}
  have r15 := r10.under Socket.{u}
  have d16 := b.socket.fn b.token
  have r17 := r14.ap r15 d16
  have r18 := r17.ap r12 b.token
  have r19 := r2.under ((Type u) → Message)
  have r20 := r19.under (Sample.{u} → Message)
  have r21 := r20.under (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r22 := r21.under Socket.{u}
  have r23 := r22.under Socket.{u}
  have r24 := r23.ap r18 messages
  have r25 := b.socket.lam messages r24
  have d26 := b.socket.fn messages
  have r27 := b.socket.lam d26 r25
  have d28 := b.socket.fn d16
  have d29 := b.socket.fn d26
  have r30 := d28.lam d29 r27
  have r31 := (b.views).use s5
  have r32 := (d28.map d29).use s5
  have d33 := d28.list
  have d34 := d29.list
  have d35 := d33.fn d34
  have r36 := r32.ap r30 d35
  have r37 := r36.ap r31 d34
  let s38 := push s5 (Socket.{u} → (Socket.{u} → (Type u)))
  have r39 := here s5 (Socket.{u} → (Socket.{u} → (Type u)))
  let s40 := push s38 Socket.{u}
  have r41 := here s38 Socket.{u}
  have r43 := here s40 Socket.{u}
  have r44 := r39.under Socket.{u}
  have r45 := r44.under Socket.{u}
  have r46 := r41.under Socket.{u}
  have d47 := b.socket.fn b.level
  have r48 := r45.ap r46 d47
  have r49 := r48.ap r43 b.level
  have r50 := r4.under (Sample.{u} → Message)
  have r51 := r50.under (Socket.{u} → (Socket.{u} → (Type u)))
  have r52 := r51.under Socket.{u}
  have r53 := r52.under Socket.{u}
  have r54 := r53.ap r49 messages
  have r55 := b.socket.lam messages r54
  have r56 := b.socket.lam d26 r55
  have d57 := b.socket.fn d47
  have r58 := d57.lam d29 r56
  have r59 := (b.kinds).use s5
  have r60 := (d57.map d29).use s5
  have d61 := d57.list
  have d62 := d61.fn d34
  have r63 := r60.ap r58 d62
  have r64 := r63.ap r59 d34
  have r65 := r6.under (Socket.{u} → (Socket.{u} → Sample.{u}))
  have r66 := r65.under Socket.{u}
  have r67 := r66.under Socket.{u}
  have r68 := r67.ap r18 messages
  have r69 := b.socket.lam messages r68
  have r70 := b.socket.lam d26 r69
  have r71 := d28.lam d29 r70
  have r72 := r32.ap r71 d35
  have r73 := r72.ap r31 d34
  have r74 := (d29.append).use s5
  have d75 := d34.fn d34
  have r76 := r74.ap r37 d75
  have r77 := r76.ap r64 d34
  have r78 := r74.ap r77 d75
  have r79 := r78.ap r73 d34
  have d80 := b.token.fn messages
  have r81 := d80.lam d34 r79
  have d82 := b.level.fn messages
  have d83 := d80.fn d34
  have r84 := d82.lam d83 r81
  have d85 := d82.fn d83
  have r86 := d80.lam d85 r84
  exact r86.weaken (n:=750) (by decide)

theorem collect : Source (@fromSocket.{u}) 130 := by
  intro α β
  let s := openLab α β
  let s1 := push s (UnitPort → Socket.{u})
  have r2 := here s (UnitPort → Socket.{u})
  let s3 := push s1 (List (Socket.{u} → (Socket.{u} → Message)))
  have r4 := here s1 (List (Socket.{u} → (Socket.{u} → Message)))
  let s5 := push s3 (Socket.{u} → (Socket.{u} → Message))
  have r6 := here s3 (Socket.{u} → (Socket.{u} → Message))
  let s7 := push s5 UnitPort
  have r8 := here s5 UnitPort
  have r10 := here s7 UnitPort
  have r11 := r2.under (List (Socket.{u} → (Socket.{u} → Message)))
  have r12 := r11.under (Socket.{u} → (Socket.{u} → Message))
  have r13 := r12.under UnitPort
  have r14 := r13.under UnitPort
  have r15 := r8.under UnitPort
  have r16 := r14.ap r15 b.socket
  have r17 := r14.ap r10 b.socket
  have r18 := r6.under UnitPort
  have r19 := r18.under UnitPort
  have d20 := b.socket.fn messages
  have r21 := r19.ap r16 d20
  have r22 := r21.ap r17 messages
  have r23 := ports.lam messages r22
  have d24 := ports.fn messages
  have r25 := ports.lam d24 r23
  have d26 := b.socket.fn d20
  have d27 := ports.fn d24
  have r28 := d26.lam d27 r25
  have r29 := (d26.map d27).use s3
  have d30 := d26.list
  have d31 := d27.list
  have d32 := d30.fn d31
  have r33 := r29.ap r28 d32
  have r34 := r33.ap r4 d31
  have r35 := d30.lam d31 r34
  have d36 := ports.fn b.socket
  have r37 := d36.lam d32 r35
  exact r37.weaken (n:=130) (by decide)
end Kit
end
end Fusion.Bridge

/- FusionFixtures -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem fixturesReady : Source fixtures 200 := by
  intro α β
  let s := openLab α β
  have r1 := (supplied in6_0).use s
  have r2 := wire0.use s
  have r3 := r2.ap r1 messages
  have r4 := (supplied in6_1).use s
  have r5 := r2.ap r4 messages
  have r6 := (supplied in6_2).use s
  have r7 := r2.ap r6 messages
  have r8 := (supplied in6_3).use s
  have r9 := r2.ap r8 messages
  have r10 := (supplied in6_4).use s
  have r11 := r2.ap r10 messages
  have r12 := (supplied in6_6).use s
  have r13 := wire1.use s
  have r14 := r13.ap r12 messages
  have r15 := (supplied in6_7).use s
  have r16 := r13.ap r15 messages
  have r17 := (supplied in6_8).use s
  have r18 := r13.ap r17 messages
  have r19 := (supplied in6_9).use s
  have r20 := r13.ap r19 messages
  have r21 := (supplied in6_10).use s
  have r22 := r13.ap r21 messages
  have r23 := sample0.use s
  have r24 := label1.use s
  have r25 := r24.ap r23 samples2
  have r26 := wire2.use s
  have r27 := r26.ap r25 messages
  have r28 := level0.use s
  have r29 := r24.ap r28 samples2
  have r30 := r26.ap r29 messages
  have r31 := sample1.use s
  have r32 := label2.use s
  have r33 := r32.ap r31 samples3
  have r34 := wire3.use s
  have r35 := r34.ap r33 messages
  have r36 := level1.use s
  have r37 := r32.ap r36 samples3
  have r38 := r34.ap r37 messages
  have r39 := sample2.use s
  have r40 := label3.use s
  have r41 := r40.ap r39 samples4
  have r42 := wire4.use s
  have r43 := r42.ap r41 messages
  have r44 := level2.use s
  have r45 := r40.ap r44 samples4
  have r46 := r42.ap r45 messages
  have r47 := (messages.emptyList).use s
  have r48 := r46.cons r47
  have r49 := r43.cons r48
  have r50 := r38.cons r49
  have r51 := r35.cons r50
  have r52 := r30.cons r51
  have r53 := r27.cons r52
  have r54 := r22.cons r53
  have r55 := r20.cons r54
  have r56 := r18.cons r55
  have r57 := r16.cons r56
  have r58 := r14.cons r57
  have r59 := r11.cons r58
  have r60 := r9.cons r59
  have r61 := r7.cons r60
  have r62 := r5.cons r61
  have r63 := r3.cons r62
  exact r63.weaken (n:=200) (by decide)

theorem arithmeticReady : Source Canopy.arithmetic 100 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := r2.under Nat
  have r6 := Domain.num.lam Domain.num r5
  have d7 := Domain.num.fn Domain.num
  have r8 := Domain.num.lam d7 r6
  have r9 := Domain.num.lam Domain.num r4
  have r10 := Domain.num.lam d7 r9
  have r11 := (Fusion.number 0).use s3
  have r12 := Domain.num.lam Domain.num r11
  have r13 := Domain.num.lam d7 r12
  have r14 := (supplied in5_0).use s
  have r15 := (supplied in5_1).use s
  have r16 := (supplied in5_2).use s
  have r17 := (supplied in5_3).use s
  have r18 := (supplied in5_4).use s
  have r19 := (supplied in5_5).use s
  have r20 := (supplied in5_6).use s
  have r21 := (supplied in5_7).use s
  have d22 := Domain.num.fn d7
  have r23 := (d22.emptyList).use s
  have r24 := r21.cons r23
  have r25 := r20.cons r24
  have r26 := r19.cons r25
  have r27 := r18.cons r26
  have r28 := r17.cons r27
  have r29 := r16.cons r28
  have r30 := r15.cons r29
  have r31 := r14.cons r30
  have r32 := r13.cons r31
  have r33 := r10.cons r32
  have r34 := r8.cons r33
  exact r34.weaken (n:=100) (by decide)

theorem numericReady : Source numeric 220 := by
  intro α β
  let s := openLab α β
  have r1 := arithmeticReady.use s
  let s2 := push s (Nat → (Nat → Nat))
  have r3 := here s (Nat → (Nat → Nat))
  let s4 := push s2 Nat
  have r5 := here s2 Nat
  have r7 := here s4 Nat
  have r8 := r3.under Nat
  have r9 := r8.under Nat
  have r10 := r5.under Nat
  have d11 := Domain.num.fn Domain.num
  have r12 := r9.ap r10 d11
  have r13 := r12.ap r7 Domain.num
  have r14 := r13.advance
  have r15 := Domain.num.lam Domain.num r14
  have r16 := Domain.num.lam d11 r15
  have d17 := Domain.num.fn d11
  have r18 := d17.lam d17 r16
  have r19 := (d17.map d17).use s
  have d20 := d17.list
  have d21 := d20.fn d20
  have r22 := r19.ap r18 d21
  have r23 := r22.ap r1 d20
  have r24 := (d17.append).use s
  have r25 := r24.ap r1 d21
  have r26 := r25.ap r23 d20
  let s27 := push s2 UnitPort
  have r28 := here s2 UnitPort
  let s29 := push s27 UnitPort
  have r30 := here s27 UnitPort
  have r31 := readPins.use s29
  have r32 := r28.under UnitPort
  have d33 := sockets2.prod sockets3
  have d34 := sockets1.prod d33
  have d35 := sockets0.prod d34
  have d36 := Domain.num.prod d35
  have d37 := messages.prod d36
  have r38 := r31.ap r32 d37
  have r39 := r38.snd messages d36
  have r40 := r39.fst Domain.num d35
  have r41 := r31.ap r30 d37
  have r42 := r41.snd messages d36
  have r43 := r42.fst Domain.num d35
  have r44 := r3.under UnitPort
  have r45 := r44.under UnitPort
  have r46 := r45.ap r40 d11
  have r47 := r46.ap r43 Domain.num
  have r48 := numbered.use s29
  have r49 := r48.ap r47 messages
  have r50 := ports.lam messages r49
  have d51 := ports.fn messages
  have r52 := ports.lam d51 r50
  have d53 := ports.fn d51
  have r54 := d17.lam d53 r52
  have r55 := (d17.map d53).use s
  have d56 := d53.list
  have d57 := d20.fn d56
  have r58 := r55.ap r54 d57
  have r59 := r58.ap r26 d56
  exact r59.weaken (n:=220) (by decide)

theorem localReady : Source localSensors 400 := by
  intro α β
  let s := openLab α β
  let s1 := push s UnitPort
  have r2 := here s UnitPort
  let s3 := push s1 UnitPort
  have r4 := here s1 UnitPort
  have r5 := readPins.use s3
  have r6 := r2.under UnitPort
  have d7 := sockets2.prod sockets3
  have d8 := sockets1.prod d7
  have d9 := sockets0.prod d8
  have d10 := Domain.num.prod d9
  have d11 := messages.prod d10
  have r12 := r5.ap r6 d11
  have r13 := r12.fst messages d10
  have r14 := ports.lam messages r13
  have d15 := ports.fn messages
  have r16 := ports.lam d15 r14
  have r17 := r5.ap r4 d11
  have r18 := r17.fst messages d10
  have r19 := (combineMessages marks).use s3
  have d20 := messages.fn messages
  have r21 := r19.ap r13 d20
  have r22 := r21.ap r18 messages
  have r23 := ports.lam messages r22
  have r24 := ports.lam d15 r23
  have d25 := ports.fn d15
  have r26 := (d25.emptyList).use s
  have r27 := r24.cons r26
  have r28 := r16.cons r27
  have r29 := numericReady.use s
  have r31 := here s Message
  have r36 := r31.under UnitPort
  have r37 := r36.under UnitPort
  have r38 := ports.lam messages r37
  have r39 := ports.lam d15 r38
  have r40 := messages.lam d25 r39
  have r41 := fixturesReady.use s
  have r42 := (messages.map d25).use s
  have d43 := messages.list
  have d44 := d25.list
  have d45 := d43.fn d44
  have r46 := r42.ap r40 d45
  have r47 := r46.ap r41 d44
  have r48 := (d25.append).use s
  have d49 := d44.fn d44
  have r50 := r48.ap r28 d49
  have r51 := r50.ap r29 d44
  have r52 := r48.ap r51 d49
  have r53 := r52.ap r47 d44
  exact r53.weaken (n:=400) (by decide)
end
end Fusion.Bridge

/- FusionPanel -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem panelsReady : Source panelSensors 1200 := by
  intro α β
  let s := openLab α β
  have r1 := localReady.use s
  let s2 := push s UnitPort
  have r3 := here s UnitPort
  have r4 := readPins.use s2
  have d5 := sockets2.prod sockets3
  have d6 := sockets1.prod d5
  have d7 := sockets0.prod d6
  have d8 := Domain.num.prod d7
  have d9 := messages.prod d8
  have r10 := r4.ap r3 d9
  have r11 := r10.snd messages d8
  have r12 := r11.snd Domain.num d7
  have r13 := r12.fst sockets0 d6
  have r14 := ports.lam sockets0 r13
  have r15 := wire0.use s
  let s16 := push s (Type 0)
  have r17 := here s (Type 0)
  have r18 := label0.use s16
  have r19 := r18.ap r17 samples1
  have r20 := wire1.use s16
  have r21 := r20.ap r19 messages
  have r22 := ground0.lam messages r21
  let s23 := push s Sample.{0}
  have r24 := here s Sample.{0}
  have r25 := case0.use s23
  have r26 := r25.ap r24 samples1
  have r27 := wire1.use s23
  have r28 := r27.ap r26 messages
  have r29 := samples0.lam messages r28
  have r30 := (lab0.refineAll).use s
  have d31 := ground0.fn messages
  have d32 := samples0.fn messages
  have d33 := sockets0.fn messages
  have d34 := sockets0.fn d33
  have d35 := d34.list
  have d36 := d32.fn d35
  have d37 := d31.fn d36
  have r38 := r30.ap r15 d37
  have r39 := r38.ap r22 d36
  have r40 := r39.ap r29 d35
  have r41 := (lab0.collect).use s
  have d42 := ports.fn messages
  have d43 := ports.fn d42
  have d44 := d43.list
  have d45 := d35.fn d44
  have r46 := r41.ap r14 d45
  have r47 := r46.ap r40 d44
  have r48 := shift00.use s16
  have r49 := r48.ap r17 ground0
  have r50 := r18.ap r49 samples1
  have r51 := r20.ap r50 messages
  have r52 := ground0.lam messages r51
  have r53 := lifted00.use s23
  have r54 := r53.ap r24 samples0
  have r55 := wire0.use s23
  have r56 := r55.ap r54 messages
  have r57 := samples0.lam messages r56
  have r58 := (lab0.refineBoth).use s
  have d59 := d31.fn d35
  have r60 := r58.ap r57 d59
  have r61 := r60.ap r52 d35
  have r62 := r46.ap r61 d44
  have r63 := shift01.use s16
  have r64 := r63.ap r17 ground1
  have r65 := label1.use s16
  have r66 := r65.ap r64 samples2
  have r67 := wire2.use s16
  have r68 := r67.ap r66 messages
  have r69 := ground0.lam messages r68
  have r70 := lifted01.use s23
  have r71 := r70.ap r24 samples1
  have r72 := r27.ap r71 messages
  have r73 := samples0.lam messages r72
  have r74 := r58.ap r73 d59
  have r75 := r74.ap r69 d35
  have r76 := r46.ap r75 d44
  have r77 := shift02.use s16
  have r78 := r77.ap r17 ground2
  have r79 := label2.use s16
  have r80 := r79.ap r78 samples3
  have r81 := wire3.use s16
  have r82 := r81.ap r80 messages
  have r83 := ground0.lam messages r82
  have r84 := lifted02.use s23
  have r85 := r84.ap r24 samples2
  have r86 := wire2.use s23
  have r87 := r86.ap r85 messages
  have r88 := samples0.lam messages r87
  have r89 := r58.ap r88 d59
  have r90 := r89.ap r83 d35
  have r91 := r46.ap r90 d44
  have r92 := shift03.use s16
  have r93 := r92.ap r17 ground3
  have r94 := label3.use s16
  have r95 := r94.ap r93 samples4
  have r96 := wire4.use s16
  have r97 := r96.ap r95 messages
  have r98 := ground0.lam messages r97
  have r99 := lifted03.use s23
  have r100 := r99.ap r24 samples3
  have r101 := wire3.use s23
  have r102 := r101.ap r100 messages
  have r103 := samples0.lam messages r102
  have r104 := r58.ap r103 d59
  have r105 := r104.ap r98 d35
  have r106 := r46.ap r105 d44
  have r107 := r12.snd sockets0 d6
  have r108 := r107.fst sockets1 d5
  have r109 := ports.lam sockets1 r108
  have r110 := wire1.use s
  let s111 := push s (Type 1)
  have r112 := here s (Type 1)
  have r113 := label1.use s111
  have r114 := r113.ap r112 samples2
  have r115 := wire2.use s111
  have r116 := r115.ap r114 messages
  have r117 := ground1.lam messages r116
  let s118 := push s Sample.{1}
  have r119 := here s Sample.{1}
  have r120 := case1.use s118
  have r121 := r120.ap r119 samples2
  have r122 := wire2.use s118
  have r123 := r122.ap r121 messages
  have r124 := samples1.lam messages r123
  have r125 := (lab1.refineAll).use s
  have d126 := ground1.fn messages
  have d127 := samples1.fn messages
  have d128 := sockets1.fn messages
  have d129 := sockets1.fn d128
  have d130 := d129.list
  have d131 := d127.fn d130
  have d132 := d126.fn d131
  have r133 := r125.ap r110 d132
  have r134 := r133.ap r117 d131
  have r135 := r134.ap r124 d130
  have r136 := (lab1.collect).use s
  have d137 := d130.fn d44
  have r138 := r136.ap r109 d137
  have r139 := r138.ap r135 d44
  have r140 := shift11.use s111
  have r141 := r140.ap r112 ground1
  have r142 := r113.ap r141 samples2
  have r143 := r115.ap r142 messages
  have r144 := ground1.lam messages r143
  have r145 := lifted11.use s118
  have r146 := r145.ap r119 samples1
  have r147 := wire1.use s118
  have r148 := r147.ap r146 messages
  have r149 := samples1.lam messages r148
  have r150 := (lab1.refineBoth).use s
  have d151 := d126.fn d130
  have r152 := r150.ap r149 d151
  have r153 := r152.ap r144 d130
  have r154 := r138.ap r153 d44
  have r155 := shift12.use s111
  have r156 := r155.ap r112 ground2
  have r157 := label2.use s111
  have r158 := r157.ap r156 samples3
  have r159 := wire3.use s111
  have r160 := r159.ap r158 messages
  have r161 := ground1.lam messages r160
  have r162 := lifted12.use s118
  have r163 := r162.ap r119 samples2
  have r164 := r122.ap r163 messages
  have r165 := samples1.lam messages r164
  have r166 := r150.ap r165 d151
  have r167 := r166.ap r161 d130
  have r168 := r138.ap r167 d44
  have r169 := shift13.use s111
  have r170 := r169.ap r112 ground3
  have r171 := label3.use s111
  have r172 := r171.ap r170 samples4
  have r173 := wire4.use s111
  have r174 := r173.ap r172 messages
  have r175 := ground1.lam messages r174
  have r176 := lifted13.use s118
  have r177 := r176.ap r119 samples3
  have r178 := wire3.use s118
  have r179 := r178.ap r177 messages
  have r180 := samples1.lam messages r179
  have r181 := r150.ap r180 d151
  have r182 := r181.ap r175 d130
  have r183 := r138.ap r182 d44
  have r184 := r107.snd sockets1 d5
  have r185 := r184.fst sockets2 sockets3
  have r186 := ports.lam sockets2 r185
  have r187 := wire2.use s
  let s188 := push s (Type 2)
  have r189 := here s (Type 2)
  have r190 := label2.use s188
  have r191 := r190.ap r189 samples3
  have r192 := wire3.use s188
  have r193 := r192.ap r191 messages
  have r194 := ground2.lam messages r193
  let s195 := push s Sample.{2}
  have r196 := here s Sample.{2}
  have r197 := case2.use s195
  have r198 := r197.ap r196 samples3
  have r199 := wire3.use s195
  have r200 := r199.ap r198 messages
  have r201 := samples2.lam messages r200
  have r202 := (lab2.refineAll).use s
  have d203 := ground2.fn messages
  have d204 := samples2.fn messages
  have d205 := sockets2.fn messages
  have d206 := sockets2.fn d205
  have d207 := d206.list
  have d208 := d204.fn d207
  have d209 := d203.fn d208
  have r210 := r202.ap r187 d209
  have r211 := r210.ap r194 d208
  have r212 := r211.ap r201 d207
  have r213 := (lab2.collect).use s
  have d214 := d207.fn d44
  have r215 := r213.ap r186 d214
  have r216 := r215.ap r212 d44
  have r217 := shift22.use s188
  have r218 := r217.ap r189 ground2
  have r219 := r190.ap r218 samples3
  have r220 := r192.ap r219 messages
  have r221 := ground2.lam messages r220
  have r222 := lifted22.use s195
  have r223 := r222.ap r196 samples2
  have r224 := wire2.use s195
  have r225 := r224.ap r223 messages
  have r226 := samples2.lam messages r225
  have r227 := (lab2.refineBoth).use s
  have d228 := d203.fn d207
  have r229 := r227.ap r226 d228
  have r230 := r229.ap r221 d207
  have r231 := r215.ap r230 d44
  have r232 := shift23.use s188
  have r233 := r232.ap r189 ground3
  have r234 := label3.use s188
  have r235 := r234.ap r233 samples4
  have r236 := wire4.use s188
  have r237 := r236.ap r235 messages
  have r238 := ground2.lam messages r237
  have r239 := lifted23.use s195
  have r240 := r239.ap r196 samples3
  have r241 := r199.ap r240 messages
  have r242 := samples2.lam messages r241
  have r243 := r227.ap r242 d228
  have r244 := r243.ap r238 d207
  have r245 := r215.ap r244 d44
  have r246 := r184.snd sockets2 sockets3
  have r247 := ports.lam sockets3 r246
  have r248 := wire3.use s
  let s249 := push s (Type 3)
  have r250 := here s (Type 3)
  have r251 := label3.use s249
  have r252 := r251.ap r250 samples4
  have r253 := wire4.use s249
  have r254 := r253.ap r252 messages
  have r255 := ground3.lam messages r254
  let s256 := push s Sample.{3}
  have r257 := here s Sample.{3}
  have r258 := case3.use s256
  have r259 := r258.ap r257 samples4
  have r260 := wire4.use s256
  have r261 := r260.ap r259 messages
  have r262 := samples3.lam messages r261
  have r263 := (lab3.refineAll).use s
  have d264 := ground3.fn messages
  have d265 := samples3.fn messages
  have d266 := sockets3.fn messages
  have d267 := sockets3.fn d266
  have d268 := d267.list
  have d269 := d265.fn d268
  have d270 := d264.fn d269
  have r271 := r263.ap r248 d270
  have r272 := r271.ap r255 d269
  have r273 := r272.ap r262 d268
  have r274 := (lab3.collect).use s
  have d275 := d268.fn d44
  have r276 := r274.ap r247 d275
  have r277 := r276.ap r273 d44
  have r278 := shift33.use s249
  have r279 := r278.ap r250 ground3
  have r280 := r251.ap r279 samples4
  have r281 := r253.ap r280 messages
  have r282 := ground3.lam messages r281
  have r283 := lifted33.use s256
  have r284 := r283.ap r257 samples3
  have r285 := wire3.use s256
  have r286 := r285.ap r284 messages
  have r287 := samples3.lam messages r286
  have r288 := (lab3.refineBoth).use s
  have d289 := d264.fn d268
  have r290 := r288.ap r287 d289
  have r291 := r290.ap r282 d268
  have r292 := r276.ap r291 d44
  have r293 := (d44.emptyList).use s
  have r294 := r292.cons r293
  have r295 := r277.cons r294
  have r296 := r245.cons r295
  have r297 := r231.cons r296
  have r298 := r216.cons r297
  have r299 := r183.cons r298
  have r300 := r168.cons r299
  have r301 := r154.cons r300
  have r302 := r139.cons r301
  have r303 := r106.cons r302
  have r304 := r91.cons r303
  have r305 := r76.cons r304
  have r306 := r62.cons r305
  have r307 := r47.cons r306
  have r308 := r1.cons r307
  exact r308.weaken (n:=1200) (by decide)
end
end Fusion.Bridge

/- FusionGauges -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem flattened {A : Type _} [Vessel A] {k} (da : Domain A k) : Source (@List.flatten A) (k+50) := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (List A))
  have r2 := here s (List (List A))
  have r4 := here s1 (List A)
  have d5 := da.list
  have r6 := d5.lam d5 r4
  have r7 := (d5.flatMap da).use s1
  have d8 := d5.list
  have d9 := d8.fn d5
  have r10 := r7.ap r6 d9
  have r11 := r10.ap r2 d5
  have r12 := d8.lam d5 r11
  refine Hit.weaken (Hit.eqn r12 ?_) (by simp only [maxPlus,Nat.max_le];omega)
  intro _;funext l; simp

theorem testsReady : Source Canopy.test 240 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 (UnitPort → (UnitPort → Message))
  have r8 := here s5 (UnitPort → (UnitPort → Message))
  let s9 := push s7 Site
  have r10 := here s7 Site
  let s11 := push s9 Site
  have r12 := here s9 Site
  have r13 := readEnds.use s11
  have r14 := r10.under Site
  have d15 := Domain.num.fn messages
  have d16 := Domain.num.fn ports
  have d17 := d15.prod d16
  have r18 := r13.ap r14 d17
  have r19 := r18.fst d15 d16
  have r20 := r2.under Nat
  have r21 := r20.under Nat
  have r22 := r21.under (UnitPort → (UnitPort → Message))
  have r23 := r22.under Site
  have r24 := r23.under Site
  have r25 := r19.ap r24 messages
  have r26 := r13.ap r12 d17
  have r27 := r26.snd d15 d16
  have r28 := r4.under Nat
  have r29 := r28.under (UnitPort → (UnitPort → Message))
  have r30 := r29.under Site
  have r31 := r30.under Site
  have r32 := r27.ap r31 ports
  have r33 := r6.under (UnitPort → (UnitPort → Message))
  have r34 := r33.under Site
  have r35 := r34.under Site
  have r36 := r27.ap r35 ports
  have r37 := r8.under Site
  have r38 := r37.under Site
  have d39 := ports.fn messages
  have r40 := r38.ap r32 d39
  have r41 := r40.ap r36 messages
  have r42 := r25.test r41
  have r43 := site.lam Domain.logic r42
  have d44 := site.fn Domain.logic
  have r45 := site.lam d44 r43
  have d46 := ports.fn d39
  have d47 := site.fn d44
  have r48 := d46.lam d47 r45
  have d49 := d46.fn d47
  have r50 := Domain.num.lam d49 r48
  have d51 := Domain.num.fn d49
  have r52 := Domain.num.lam d51 r50
  have d53 := Domain.num.fn d51
  have r54 := Domain.num.lam d53 r52
  exact r54.weaken (n:=240) (by decide)

theorem inputsReady : Source inputs 1400 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Site
  have r8 := here s5 Site
  let s9 := push s7 Site
  have r10 := here s7 Site
  have r11 := readEnds.use s9
  have r12 := r8.under Site
  have d13 := Domain.num.fn messages
  have d14 := Domain.num.fn ports
  have d15 := d13.prod d14
  have r16 := r11.ap r12 d15
  have r17 := r16.fst d13 d14
  have r18 := r4.under Nat
  have r19 := r18.under Site
  have r20 := r19.under Site
  have r21 := r17.ap r20 messages
  have r22 := r11.ap r10 d15
  have r23 := r22.fst d13 d14
  have r24 := r6.under Site
  have r25 := r24.under Site
  have r26 := r23.ap r25 messages
  have r27 := r21.test r26
  have r28 := site.lam Domain.logic r27
  have d29 := site.fn Domain.logic
  have r30 := site.lam d29 r28
  have r31 := r16.snd d13 d14
  have r32 := r31.ap r20 ports
  have r33 := r22.snd d13 d14
  have r34 := r33.ap r25 ports
  have r35 := r32.test r34
  have r36 := site.lam Domain.logic r35
  have r37 := site.lam d29 r36
  have r38 := parked.use s9
  have r39 := r32.test r38
  have r40 := site.lam Domain.logic r39
  have r41 := site.lam d29 r40
  have d42 := site.fn d29
  have r43 := (d42.emptyList).use s5
  have r44 := r41.cons r43
  have r45 := r37.cons r44
  have r46 := r30.cons r45
  let s47 := push s5 Nat
  have r48 := here s5 Nat
  let s49 := push s47 Site
  have r50 := here s47 Site
  let s51 := push s49 Site
  have r52 := here s49 Site
  have r53 := readEnds.use s51
  have r54 := r50.under Site
  have r55 := r53.ap r54 d15
  have r56 := r55.fst d13 d14
  have r57 := r18.under Nat
  have r58 := r57.under Site
  have r59 := r58.under Site
  have r60 := r56.ap r59 messages
  have r61 := r53.ap r52 d15
  have r62 := r61.fst d13 d14
  have r63 := r6.under Nat
  have r64 := r63.under Site
  have r65 := r64.under Site
  have r66 := r62.ap r65 messages
  have r67 := r48.under Site
  have r68 := r67.under Site
  have r69 := r62.ap r68 messages
  have r70 := (combineMessages marks).use s51
  have d71 := messages.fn messages
  have r72 := r70.ap r66 d71
  have r73 := r72.ap r69 messages
  have r74 := r60.test r73
  have r75 := site.lam Domain.logic r74
  have r76 := site.lam d29 r75
  have d77 := ports.fn messages
  have d78 := ports.fn d77
  have r79 := panelsReady.use s47
  have r80 := (flattened d78).use s47
  have d81 := d78.list
  have r82 := r80.ap r79 d81
  have r83 := testsReady.use s47
  have d84 := d78.fn d42
  have d85 := Domain.num.fn d84
  have d86 := Domain.num.fn d85
  have r87 := r83.ap r57 d86
  have r88 := r87.ap r63 d85
  have r89 := r88.ap r48 d84
  have r90 := (d78.map d42).use s47
  have d91 := d42.list
  have d92 := d81.fn d91
  have r93 := r90.ap r89 d92
  have r94 := r93.ap r82 d91
  have r95 := r76.cons r94
  have r96 := Domain.num.lam d91 r95
  have r97 := (supplied in5_10).use s5
  have r98 := r2.under Nat
  have r99 := r98.under Nat
  have d100 := Domain.num.list
  have r101 := r97.ap r99 d100
  have r102 := (Domain.num.flatMap d42).use s5
  have d103 := d100.fn d91
  have r104 := r102.ap r96 d103
  have r105 := r104.ap r101 d91
  have r106 := (d42.append).use s5
  have d107 := d91.fn d91
  have r108 := r106.ap r46 d107
  have r109 := r108.ap r105 d91
  have r110 := Domain.num.lam d91 r109
  have d111 := Domain.num.fn d91
  have r112 := Domain.num.lam d111 r110
  have d113 := Domain.num.fn d111
  have r114 := Domain.num.lam d113 r112
  exact r114.weaken (n:=1400) (by decide)

theorem instrumentsReady : Source instruments 1500 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := inputsReady.use s3
  have r6 := r2.under Nat
  have d7 := site.fn Domain.logic
  have d8 := site.fn d7
  have d9 := d8.list
  have d10 := Domain.num.fn d9
  have d11 := Domain.num.fn d10
  have r12 := r5.ap r6 d11
  have r13 := r12.ap r4 d10
  have r14 := (supplied in5_10).use s3
  have d15 := Domain.num.list
  have r16 := r14.ap r6 d15
  have r17 := (Domain.num.flatMap d8).use s3
  have d18 := d15.fn d9
  have r19 := r17.ap r13 d18
  have r20 := r19.ap r16 d9
  have r21 := Domain.num.lam d9 r20
  have r22 := (supplied in5_10).use s1
  have r23 := r22.ap r2 d15
  have r24 := (Domain.num.flatMap d8).use s1
  have r25 := r24.ap r21 d18
  have r26 := r25.ap r23 d9
  have r27 := Domain.num.lam d9 r26
  exact r27.weaken (n:=1500) (by decide)

theorem durationReady : Source duration 25 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (Fusion.number 2).use s1
  have r4 := (supplied in5_5).use s1
  have d5 := Domain.num.fn Domain.num
  have r6 := r4.ap r3 d5
  have r7 := r6.ap r2 Domain.num
  have r8 := r6.ap r7 Domain.num
  have r9 := Domain.num.lam Domain.num r8
  exact r9.weaken (n:=25) (by decide)
end
end Fusion.Bridge

/- FusionReceivers -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

def closes {A : Type _} (g : List A → List (List A)) :=
  g [] = [[]] ∧ ∀ x l, g (x::l) = g l ++ (g l).map (x :: ·)

theorem selectable {A : Type _} (g : List A → List (List A)) :
    closes g ↔ g = selections := by
  constructor
  · rintro ⟨f,z⟩
    funext l
    induction l with
    | nil => exact f
    | cons a l h => rw [z,h];rfl
  rintro rfl
  exact ⟨rfl,fun _ _ => rfl⟩

theorem closesReady {A : Type _} [Vessel A] {k} (da : Domain A k) : Source (@closes A) (k+80) := by
  intro α β
  let s := openLab α β
  let s1 := push s ((List A) → (List (List A)))
  have r2 := here s ((List A) → (List (List A)))
  have r3 := (da.emptyList).use s1
  have d4 := da.list
  have d5 := d4.list
  have r6 := r2.ap r3 d5
  have r7 := (d4.emptyList).use s1
  have r8 := r3.cons r7
  have r9 := r6.test r8
  let s10 := push s1 A
  have r11 := here s1 A
  let s12 := push s10 (List A)
  have r13 := here s10 (List A)
  have r14 := r11.under (List A)
  have r15 := r14.cons r13
  have r16 := r2.under A
  have r17 := r16.under (List A)
  have r18 := r17.ap r15 d5
  have r19 := r17.ap r13 d5
  have r21 := here s12 (List A)
  have r22 := r14.under (List A)
  have r23 := r22.cons r21
  have r24 := d4.lam d4 r23
  have r25 := (d4.map d4).use s12
  have d26 := d5.fn d5
  have r27 := r25.ap r24 d26
  have r28 := r27.ap r19 d5
  have r29 := (d4.append).use s12
  have r30 := r29.ap r19 d26
  have r31 := r30.ap r28 d5
  have r32 := r18.test r31
  have r33 := d4.all r32
  have r34 := da.all r33
  have r35 := r9.both r34
  have d36 := d4.fn d5
  have r37 := d36.lam Domain.logic r35
  exact r37.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem selectionsReady {A : Type _} [Vessel A] {k} (da : Domain A k) :
    Source (@selections A) (k+102) := by
  have e := (da.list.fn da.list.list).cutoff (closesReady da) selectable
  exact e.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem readoutReady : Source (@readout Site) 240 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 Site
  have r4 := here s1 Site
  let s5 := push s3 Site
  have r6 := here s3 Site
  have r8 := here s5 (Site → (Site → Prop))
  have r9 := r4.under Site
  have r10 := r9.under (Site → (Site → Prop))
  have d11 := site.fn Domain.logic
  have r12 := r8.ap r10 d11
  have r13 := r6.under (Site → (Site → Prop))
  have r14 := r12.ap r13 Domain.logic
  have d15 := site.fn d11
  have r16 := d15.lam Domain.logic r14
  have r17 := (d15.filter).use s5
  have d18 := d15.list
  have d19 := d18.fn d18
  have r20 := r17.ap r16 d19
  have r21 := r2.under Site
  have r22 := r21.under Site
  have r23 := r20.ap r22 d18
  have r24 := r8.ap r13 d11
  have r25 := r24.ap r10 Domain.logic
  have r26 := d15.lam Domain.logic r25
  have r27 := r17.ap r26 d19
  have r28 := r27.ap r22 d18
  have r29 := r23.pair r28
  have d30 := d18.prod d18
  have r31 := site.lam d30 r29
  have d32 := site.fn d30
  have r33 := site.lam d32 r31
  have d34 := site.fn d32
  have r35 := d18.lam d34 r33
  exact r35.weaken (n:=240) (by decide)

theorem cardsReady : Source (@cards Site) 400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  have d3 := site.fn Domain.logic
  have d4 := site.fn d3
  have r5 := (selectionsReady d4).use s1
  have d6 := d4.list
  have d7 := d6.list
  have r8 := r5.ap r2 d7
  have r9 := (pairings d6 d6).use s1
  have d10 := d6.prod d6
  have d11 := d10.list
  have d12 := d7.fn d11
  have r13 := r9.ap r8 d12
  have r14 := r13.ap r8 d11
  have r15 := d6.lam d11 r14
  exact r15.weaken (n:=400) (by decide)

theorem plugsReady : Source (@plugs Site) 500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  have r3 := cardsReady.use s1
  have d4 := site.fn Domain.logic
  have d5 := site.fn d4
  have d6 := d5.list
  have d7 := d6.prod d6
  have d8 := d7.list
  have r9 := r3.ap r2 d8
  have r10 := (pairings d7 d7).use s1
  have d11 := d7.prod d7
  have d12 := d11.list
  have d13 := d8.fn d12
  have r14 := r10.ap r9 d13
  have r15 := r14.ap r9 d12
  have r16 := (pairings d7 d11).use s1
  have d17 := d7.prod d11
  have d18 := d17.list
  have d19 := d12.fn d18
  have r20 := r16.ap r9 d19
  have r21 := r20.ap r15 d18
  have r22 := d6.lam d18 r21
  exact r22.weaken (n:=500) (by decide)

theorem pathsReady : Source (@path Site) 500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r4 := here s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  let s5 := push s3 Site
  have r6 := here s3 Site
  let s7 := push s5 Site
  have r8 := here s5 Site
  let s9 := push s7 Site
  have r10 := here s7 Site
  let s11 := push s9 Site
  have r12 := here s9 Site
  have r13 := readoutReady.use s11
  have r14 := r2.under (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r15 := r14.under Site
  have r16 := r15.under Site
  have r17 := r16.under Site
  have r18 := r17.under Site
  have d19 := site.fn Domain.logic
  have d20 := site.fn d19
  have d21 := d20.list
  have d22 := d21.prod d21
  have d23 := site.fn d22
  have d24 := site.fn d23
  have r25 := r13.ap r18 d24
  have r26 := r6.under Site
  have r27 := r26.under Site
  have r28 := r27.under Site
  have r29 := r25.ap r28 d23
  have r30 := r10.under Site
  have r31 := r29.ap r30 d22
  have r32 := r25.ap r30 d23
  have r33 := r8.under Site
  have r34 := r33.under Site
  have r35 := r32.ap r34 d22
  have r36 := r32.ap r12 d22
  have r37 := r35.pair r36
  have r38 := r31.pair r37
  have d39 := d22.prod d22
  have d40 := d22.prod d39
  have r41 := (d40.mem).use s11
  have d42 := d40.list
  have d43 := d42.fn Domain.logic
  have r44 := r41.ap r38 d43
  have r45 := r4.under Site
  have r46 := r45.under Site
  have r47 := r46.under Site
  have r48 := r47.under Site
  have r49 := r44.ap r48 Domain.logic
  have r50 := site.lam Domain.logic r49
  have r51 := site.lam d19 r50
  have r52 := site.lam d20 r51
  have d53 := site.fn d20
  have r54 := site.lam d53 r52
  have d55 := site.fn d53
  have r56 := d42.lam d55 r54
  have d57 := d42.fn d55
  have r58 := d21.lam d57 r56
  exact r58.weaken (n:=500) (by decide)

theorem soundReady : Source (@sound Site) 600 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r4 := here s1 (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  let s5 := push s3 Site
  have r6 := here s3 Site
  let s7 := push s5 Site
  have r8 := here s5 Site
  have r9 := pathsReady.use s7
  have r10 := r2.under (List (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × (((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))) × ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))))
  have r11 := r10.under Site
  have r12 := r11.under Site
  have d13 := site.fn Domain.logic
  have d14 := site.fn d13
  have d15 := d14.list
  have d16 := d15.prod d15
  have d17 := d16.prod d16
  have d18 := d16.prod d17
  have d19 := d18.list
  have d20 := site.fn d14
  have d21 := site.fn d20
  have d22 := d19.fn d21
  have r23 := r9.ap r12 d22
  have r24 := r4.under Site
  have r25 := r24.under Site
  have r26 := r23.ap r25 d21
  have r27 := r6.under Site
  have r28 := r26.ap r27 d20
  have r29 := r28.ap r8 d14
  have r30 := (accReady site).use s7
  have r31 := r30.ap r29 d13
  have r32 := r31.ap r27 Domain.logic
  have r33 := site.lam Domain.logic r32
  have r34 := site.lam d13 r33
  have r35 := d19.lam d14 r34
  have d36 := d19.fn d14
  have r37 := d15.lam d36 r35
  exact r37.weaken (n:=600) (by decide)

theorem surveyReady : Source (@survey Site) 900 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 (List (Site → (Site → Prop)))
  have r8 := here s5 (List (Site → (Site → Prop)))
  have r9 := soundReady.use s7
  have d10 := site.fn Domain.logic
  have d11 := site.fn d10
  have d12 := d11.list
  have d13 := d12.prod d12
  have d14 := d13.prod d13
  have d15 := d13.prod d14
  have d16 := d15.list
  have d17 := d16.fn d11
  have r18 := r9.ap r8 d17
  have r19 := plugsReady.use s7
  have r20 := r19.ap r8 d16
  have r21 := (selectionsReady d15).use s7
  have d22 := d16.list
  have r23 := r21.ap r20 d22
  have r24 := (d16.map d11).use s7
  have d25 := d22.fn d12
  have r26 := r24.ap r18 d25
  have r27 := r26.ap r23 d12
  have r28 := (d11.append).use s7
  have d29 := d12.fn d12
  have r30 := r28.ap r8 d29
  have r31 := r30.ap r27 d12
  have r32 := d12.lam d12 r31
  have r33 := Domain.num.lam d29 r32
  have r34 := r2.under Nat
  have r35 := r4.iterate r34 r33 d12 (fun i => survey i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r36 := Domain.num.lam d12 r35
  have d37 := Domain.num.fn d12
  have r38 := d12.lam d37 r36
  exact r38.weaken (n:=900) (by decide)

theorem tapesReady : Source (@tapes Site) 600 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 (Nat → Site)
  have r4 := here s1 (Nat → Site)
  let s5 := push s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r6 := here s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := r4.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r10 := r9.under Nat
  have r11 := r10.ap r8 site
  have r12 := readoutReady.use s7
  have r13 := r2.under (Nat → Site)
  have r14 := r13.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r15 := r14.under Nat
  have d16 := site.fn Domain.logic
  have d17 := site.fn d16
  have d18 := d17.list
  have d19 := d18.prod d18
  have d20 := site.fn d19
  have d21 := site.fn d20
  have r22 := r12.ap r15 d21
  have r23 := r22.ap r11 d20
  have r24 := r23.ap r11 d19
  have r25 := (d19.mem).use s7
  have d26 := d19.list
  have d27 := d26.fn Domain.logic
  have r28 := r25.ap r24 d27
  have r29 := r6.under Nat
  have r30 := r28.ap r29 Domain.logic
  have r31 := Domain.num.lam Domain.logic r30
  have d32 := Domain.num.fn Domain.logic
  have r33 := d26.lam d32 r31
  have r34 := cardsReady.use s3
  have r35 := r34.ap r13 d26
  have r36 := (selectionsReady d19).use s3
  have d37 := d26.list
  have r38 := r36.ap r35 d37
  have r39 := (d26.map d32).use s3
  have d40 := d32.list
  have d41 := d37.fn d40
  have r42 := r39.ap r33 d41
  have r43 := r42.ap r38 d40
  have d44 := Domain.num.fn site
  have r45 := d44.lam d40 r43
  have d46 := d44.fn d40
  have r47 := d18.lam d46 r45
  exact r47.weaken (n:=600) (by decide)
end
end Fusion.Bridge

/- FusionPrimer -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem trackReady : Source track 80 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Prop)
  have r2 := here s (Nat → Prop)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r6 := here s3 Nat
  have r7 := r6.advance
  have r8 := r4.under Nat
  have r9 := r8.test r7
  have r10 := r2.under Nat
  have r11 := r10.under Nat
  have r12 := r11.ap r6 Domain.logic
  have r13 := r9.both r12
  have r14 := Domain.num.lam Domain.logic r13
  have d15 := Domain.num.fn Domain.logic
  have r16 := Domain.num.lam d15 r14
  have d17 := Domain.num.fn d15
  have r18 := d15.lam d17 r16
  exact r18.weaken (n:=80) (by decide)

theorem ignitionReady : Source ignition 650 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Nat → Prop))
  have r2 := here s (List (Nat → Prop))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r7 := Hit.no s5
  have r8 := Domain.num.lam Domain.logic r7
  have d9 := Domain.num.fn Domain.logic
  have r10 := (d9.atD).use s3
  have r11 := r2.under Nat
  have d12 := d9.fn d9
  have d13 := Domain.num.fn d12
  have r14 := r10.ap r11 d13
  have r15 := r14.ap r4 d12
  have r16 := r15.ap r8 d9
  have r17 := trackReady.use s3
  have d18 := Domain.num.fn d9
  have r19 := r17.ap r16 d18
  have r20 := (Fusion.number 0).use s3
  have r21 := descentReady.use s3
  have d22 := Domain.num.fn tree
  have r23 := r21.ap r19 d22
  have r24 := r23.ap r20 tree
  have r25 := Domain.num.lam tree r24
  have r26 := fork.use s1
  have r27 := r26.ap r25 tree
  have d28 := d9.list
  have r29 := d28.lam tree r27
  exact r29.weaken (n:=650) (by decide)

theorem sparkReady : Source spark 60 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (Fusion.number 2).use s1
  have r4 := r2.advance
  have r5 := (supplied in5_5).use s1
  have d6 := Domain.num.fn Domain.num
  have r7 := r5.ap r3 d6
  have r8 := r7.ap r4 Domain.num
  have r9 := Domain.num.lam Domain.num r8
  exact r9.weaken (n:=60) (by decide)

theorem primeReady : Source prime 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Nat → Prop))
  have r2 := here s (List (Nat → Prop))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := sparkReady.use s3
  have r6 := ignitionReady.use s3
  have r7 := r2.under Nat
  have r8 := r6.ap r7 tree
  have d9 := Domain.num.fn Domain.logic
  have r10 := (d9.len).use s3
  have r11 := r10.ap r7 Domain.num
  have r12 := (supplied in5_0).use s3
  have d13 := Domain.num.fn Domain.num
  have r14 := r12.ap r11 d13
  have r15 := r14.ap r4 Domain.num
  have r16 := runReady.use s3
  have d17 := tree.fn d13
  have r18 := r16.ap r5 d17
  have r19 := r18.ap r8 d13
  have r20 := r19.ap r15 Domain.num
  have r21 := Domain.num.lam Domain.num r20
  have d22 := d9.list
  have r23 := d22.lam d13 r21
  exact r23.weaken (n:=800) (by decide)

theorem spectrumReady : Source spectrum 2000 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := instrumentsReady.use s1
  have d4 := site.fn Domain.logic
  have d5 := site.fn d4
  have d6 := d5.list
  have r7 := r3.ap r2 d6
  have r8 := durationReady.use s1
  have r9 := r8.ap r2 Domain.num
  have r10 := surveyReady.use s1
  have d11 := Domain.num.fn d6
  have r12 := r10.ap r7 d11
  have r13 := r12.ap r9 d6
  have r14 := stationReady.use s1
  have r15 := tapesReady.use s1
  have d16 := Domain.num.fn site
  have d17 := Domain.num.fn Domain.logic
  have d18 := d17.list
  have d19 := d16.fn d18
  have r20 := r15.ap r13 d19
  have r21 := r20.ap r14 d18
  have r22 := Domain.num.lam d18 r21
  exact r22.weaken (n:=2000) (by decide)

theorem fuelStep : Source (fun (_ w : Nat) => prime (spectrum w) w) 2100 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := spectrumReady.use s3
  have d6 := Domain.num.fn Domain.logic
  have d7 := d6.list
  have r8 := r5.ap r4 d7
  have r9 := primeReady.use s3
  have d10 := Domain.num.fn Domain.num
  have r11 := r9.ap r8 d10
  have r12 := r11.ap r4 Domain.num
  have r13 := Domain.num.lam Domain.num r12
  have r14 := Domain.num.lam d10 r13
  exact r14.weaken (n:=2100) (by decide)

theorem fuelReady : Source fuel 2200 := by
  have a := Domain.num.recursion (f:=fuel) (Fusion.number 1) fuelStep rfl (fun _ => rfl)
  exact a.weaken (n:=2200) (by decide)
end
end Fusion.Bridge

/- FusionColumns -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

structure Column (E : Nat → Type) where
  val : (i : Nat) → E i

instance columnVessel {E : Nat → Type} [∀ i, Vessel (E i)] : Vessel (Column E) where
  carrier := (i : Nat) → Bin (E i)
  put x i := put (x.val i)
  get y := ⟨fun i => get (E i) (y i)⟩
  back x := congrArg Column.mk (funext fun i => put_back (x.val i))
  forth y := funext fun i => put_forth (y i)

theorem columnEq {E : Nat → Type} {a b : Column E} :
    a = b ↔ ∀ i, a.val i = b.val i := by
  constructor
  · rintro rfl i
    rfl
  intro h
  exact congrArg Column.mk (funext h)

def replaceAt {E : Nat → Type} (v : Column E) (i : Nat) (x : E i) : Column E :=
  ⟨fun j => if h : i = j then h ▸ x else v.val j⟩

theorem anyCell {E : Nat → Type} (v : Column E) (i : Nat) (x : E i) :
    ∃ a : Column E, a.val i = x :=
  ⟨replaceAt v i x, by simp [replaceAt]⟩

instance laneStore : (i : Nat) → Vessel (Lane i)
  | 0 => inferInstanceAs (Vessel Nat)
  | i+1 => @maps _ _ (laneStore i) (laneStore i)

instance tierStore : (i : Nat) → Vessel (Tier i)
  | 0 => inferInstanceAs (Vessel Tree)
  | i+1 => @maps _ _ (tierStore i) (tierStore i)

structure Cascade (E : Nat → Type) [∀ i, Vessel (E i)] : Prop where
  ground : Domain (E 0) 8
  rise : ∀ d, arrows (name (E d)) (name (E d)) = name (E (d+1))

theorem lanes : Cascade Lane := by
  constructor
  · exact Domain.num.weaken (n:=8) (by decide)
  intro d
  rfl

theorem levels : Cascade Tier := by
  constructor
  · exact tree.weaken (n:=8) (by decide)
  intro d
  rfl

def useLane (d : Nat) (f : Lane (d+1)) (x : Lane d) := f x

def useTier (d : Nat) (f : Tier (d+1)) (x : Tier d) := f x

theorem laneApply (d) (f : Lane (d+1)) (x : Lane d) :
    evaluate (.pair (name (Lane d)) (jar f)) (jar x) = jar (useLane d f x) :=
  application (f : Lane d → Lane d) x

theorem tierApply (d) (f : Tier (d+1)) (x : Tier d) :
    evaluate (.pair (name (Tier d)) (jar f)) (jar x) = jar (useTier d f x) :=
  application (f : Tier d → Tier d) x
end
end Fusion.Bridge

/- FusionSelectors -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
universe i
variable {I : Type i} {s : Lab I} {k n m j : Nat} {E : Nat → Type}
  [∀ d, Vessel (E d)]

theorem Cascade.lookup (e : Cascade E) {x : I → Nat} (z : Hit s x k) :
    Seen s (fun i => name (E (x i))) (max (max 8 k+1) 2+1) := by
  apply loop (a:=fun _ d => name (E d)) (e.ground.use s) _ z
  obtain ⟨p,h,_⟩ := labLeft s
  have a := collides in0_0 h h
  exact ⟨_,collides in0_3 a a,fun _ c => e.rise c⟩

theorem columnFiber {a : Particle} {s : Samples}
    (e : ∀ n, a (natural n :: s) = name (E n)) :
    fiber a s = fun n => Bin (E n) := by
  funext d
  rw [fiber,e]
  rfl

theorem Cascade.columns (e : Cascade E) : Domain (Column E) 11 := by
  intro α β
  let t := openLab α β
  obtain ⟨a,h,q⟩ := e.lookup (here t Nat)
  refine ⟨_,collides in1_10 h h,?_⟩
  intro i
  have b := columnFiber (E:=E) (s:=i) (a:=a) fun n => q (i,n)
  change Dot.space ((n : Nat) → fiber a i n) = _
  rw [b]
  rfl

theorem Cascade.peek (e : Cascade E) {x : I → Column E} {d : I → Nat}
    (p : Hit s x n) (a : Hit s d m) :
    Seen s (fun i => jar ((x i).val (d i))) (max 10 (max n m+1)+1) := by
  obtain ⟨b,h,q⟩ := e.lookup (here s Nat)
  obtain ⟨v,u,t⟩ := Seen.join p a in0_2
  refine ⟨_,collides in1_12 h u,?_⟩
  intro i
  have w := columnFiber (E:=E) (s:=s.feed i) (a:=b) fun n => q (i,n)
  rw [inspect,t]
  change ifPoint ((n : Nat) → fiber b (s.feed i) n) (jar (x i)) _ = _
  rw [w]
  change ifPoint ((n : Nat) → Bin (E n)) (.point (put (x i))) _ = _
  rw [ifHere]
  change ifPoint (Ground Nat) (.point (ULift.up (d i))) _ = _
  rw [ifHere]
  rfl

def agree (d : Nat) (x y : Column E) := x.val d = y.val d

theorem Cascade.matching (e : Cascade E) : Source (@agree E) 70 := by
  intro α β
  let t := openLab α β
  let s := push t Nat
  let u := push s (Column E)
  have r := ((here t Nat).under (Column E)).under (Column E)
  have x := e.peek ((here s (Column E)).under (Column E)) r
  have y := e.peek (here u (Column E)) r
  have p : Hit (push u (Column E)) (fun i => agree i.1.1.2 i.1.2 i.2) 15 := by
    refine Seen.change ((x.join y in0_12).weaken (n:=15) (by decide)) ?_
    exact fun i => Fusion.compare (i.1.2.val i.1.1.2) (i.2.val i.1.1.2)
  have z := e.columns
  have d := z.fn Domain.logic
  exact (Domain.num.lam (z.fn d) (z.lam d (z.lam Domain.logic p))).weaken (n:=70) (by decide)

theorem Cascade.baseValue (e : Cascade E) :
    Source (fun x : Column E => x.val 0) 30 := by
  intro α β
  let s := openLab α β
  have y := e.peek (here s (Column E)) ((Fusion.number 0).use _)
  exact (e.columns.lam e.ground y).weaken (n:=30) (by decide)
end
end Fusion.Bridge

/- FusionActions -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
variable {E : Nat → Type} [∀ d, Vessel (E d)]
  {op : ∀ d, E (d+1) → E d → E d}

def acts (g : ∀ d, E (d+1) → E d → E d) (d : Nat) (f x y : Column E) :=
  g d (f.val (d+1)) (x.val d) = y.val d

theorem Cascade.evaluate (e : Cascade E)
    (law : ∀ d (f : E (d+1)) (x : E d),
      Fusion.evaluate (.pair (name (E d)) (jar f)) (jar x) = jar (op d f x)) :
    Source (acts op) 80 := by
  intro α β
  let t := openLab α β
  let s := push t Nat
  let u := push s (Column E)
  let v := push u (Column E)
  have r := (((here t Nat).under (Column E)).under (Column E)).under (Column E)
  have f := e.peek (((here s (Column E)).under (Column E)).under (Column E)) r.advance
  have x := e.peek ((here u (Column E)).under (Column E)) r
  have y := e.peek (here v (Column E)) r
  have q := (((e.lookup r).join f in0_2).join x in0_4).join y in0_12
  have p : Hit (push v (Column E)) (fun i => acts op i.1.1.1.2 i.1.1.2 i.1.2 i.2) 25 := by
    refine Seen.change (q.weaken (n:=25) (by decide)) ?_
    intro i
    dsimp only
    rw [law,Fusion.compare]
    rfl
  have z := e.columns
  have d := z.fn Domain.logic
  exact (Domain.num.lam (z.fn (z.fn d))
    (z.lam (z.fn d) (z.lam d (z.lam Domain.logic p)))).weaken (n:=80) (by decide)

abbrev Wires := Column Lane

abbrev Tower := Column Tier

theorem columnLane : Domain Wires 11 := lanes.columns

theorem columnTier : Domain Tower 11 := levels.columns

theorem wireAction : Source (acts useLane) 80 := lanes.evaluate laneApply

theorem towerAction : Source (acts useTier) 80 := levels.evaluate tierApply

theorem wireBase : Source (fun x : Wires => (x.val 0 : Nat)) 30 := lanes.baseValue

theorem rootBase : Source (fun x : Tower => (x.val 0 : Tree)) 30 := levels.baseValue
end
end Fusion.Bridge

/- FusionCells -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

def row (s : Frame) (i : Nat) : Wires := ⟨fun d => s d i⟩

instance (priority := high) : Vessel Frame :=
  vesselOf row (fun f d i => (f i).val d) (fun _ => rfl) (fun _ => rfl)

theorem frames : Domain Frame 12 := (Domain.num.fn columnLane).new rfl

theorem rows : Source row 20 := by
  intro α β
  have a := Domain.num.fn columnLane
  have r := here (openLab α β) Frame
  have t := repack r (g:=fun i => row i.2) (fun _ => rfl)
  exact (frames.lam a t).weaken (n:=20) (by decide)

def populated (n : Nat) : Wires :=
  ⟨fun | 0 => (n : Nat) | j+1 => blank (j+1)⟩

theorem zeros (q : Wires) : (q.val 0 = (0 : Nat) ∧ ∀ d x, acts useLane d q x q)
    ↔ q = populated 0 := by
  constructor
  · rintro ⟨h,a⟩
    apply columnEq.mpr
    intro i
    rw [show (populated 0).val i = blank i from by cases i <;> rfl]
    induction i with
    | zero => exact h
    | succ d ih =>
      funext x
      obtain ⟨t,rfl⟩ := anyCell q d x
      exact (a d t).trans ih
  rintro rfl
  refine ⟨rfl,fun d x => ?_⟩
  change blank d = _
  cases d <;> rfl

theorem firstOnly (n : Nat) (a : Wires) :
    (a.val 0 = n ∧ ∀ d, agree (d+1) a (populated 0)) ↔ a = populated n := by
  constructor
  · rintro ⟨h,q⟩
    exact columnEq.mpr fun | 0 => h | d+1 => q d
  rintro rfl
  exact ⟨rfl,fun _ => rfl⟩

def implant (s : Frame) (d i : Nat) (x : Frame) : Frame := setPort s d i (x d 0)

theorem oneEdit (s : Frame) (d i : Nat) (x t : Frame) :
    (∀ k j, if d = k ∧ j = i then agree k (row t j) (row x 0)
      else agree k (row t j) (row s j)) ↔ t = implant s d i x := by
  have check (k j) : implant s d i x k j =
      if d = k ∧ j = i then x k 0 else s k j := by
    unfold implant setPort
    by_cases h : d = k
    · subst k
      simp
    simp [h]
  rw [funext_iff]
  apply forall_congr'
  intro k
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [check]
  by_cases h : d = k ∧ j = i
  · simp only [ite_eq_left h];rfl
  simp only [ite_eq_right h];rfl
end
end Fusion.Bridge

/- FusionEdits -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem zeroLane : Source (populated 0) 140 := by
  intro α β
  let s := openLab α β
  let s1 := push s Wires
  have r2 := here s Wires
  have r3 := wireBase.use s1
  have r4 := r3.ap r2 Domain.num
  have r5 := (Fusion.number 0).use s1
  have r6 := r4.test r5
  let s7 := push s1 Nat
  have r8 := here s1 Nat
  let s9 := push s7 Wires
  have r10 := here s7 Wires
  have r11 := wireAction.use s9
  have r12 := r8.under Wires
  have d13 := columnLane.fn Domain.logic
  have d14 := columnLane.fn d13
  have d15 := columnLane.fn d14
  have r16 := r11.ap r12 d15
  have r17 := r2.under Nat
  have r18 := r17.under Wires
  have r19 := r16.ap r18 d14
  have r20 := r19.ap r10 d13
  have r21 := r20.ap r18 Domain.logic
  have r22 := columnLane.all r21
  have r23 := Domain.num.all r22
  have r24 := r6.both r23
  have r25 := columnLane.solve r24 (out:=fun _ => populated 0) (fun _ => zeros)
  exact r25.weaken (n:=140) (by decide)

theorem freshLane : Source populated 240 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Wires
  have r4 := here s1 Wires
  have r5 := wireBase.use s3
  have r6 := r5.ap r4 Domain.num
  have r7 := r2.under Wires
  have r8 := r6.test r7
  let s9 := push s3 Nat
  have r10 := here s3 Nat
  have r11 := r10.advance
  have r12 := zeroLane.use s9
  have r13 := (lanes.matching).use s9
  have d14 := columnLane.fn Domain.logic
  have d15 := columnLane.fn d14
  have r16 := r13.ap r11 d15
  have r17 := r4.under Nat
  have r18 := r16.ap r17 d14
  have r19 := r18.ap r12 Domain.logic
  have r20 := Domain.num.all r19
  have r21 := r8.both r20
  have r22 := columnLane.solve r21 (out:=fun k => populated k.2) (fun k => firstOnly k.2)
  have r23 := Domain.num.lam columnLane r22
  exact r23.weaken (n:=240) (by decide)

theorem implantReady : Source implant 200 := by
  intro α β
  let s := openLab α β
  let s1 := push s Frame
  have r2 := here s Frame
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Frame
  have r8 := here s5 Frame
  let s9 := push s7 Frame
  have r10 := here s7 Frame
  let s11 := push s9 Nat
  have r12 := here s9 Nat
  let s13 := push s11 Nat
  have r14 := here s11 Nat
  have r15 := r4.under Nat
  have r16 := r15.under Frame
  have r17 := r16.under Frame
  have r18 := r17.under Nat
  have r19 := r18.under Nat
  have r20 := r12.under Nat
  have r21 := r19.test r20
  have r22 := r6.under Frame
  have r23 := r22.under Frame
  have r24 := r23.under Nat
  have r25 := r24.under Nat
  have r26 := r14.test r25
  have r27 := r21.both r26
  have r28 := rows.use s13
  have r29 := r10.under Nat
  have r30 := r29.under Nat
  have d31 := Domain.num.fn columnLane
  have r32 := r28.ap r30 d31
  have r33 := r32.ap r14 columnLane
  have r34 := (Fusion.number 0).use s13
  have r35 := r8.under Frame
  have r36 := r35.under Nat
  have r37 := r36.under Nat
  have r38 := r28.ap r37 d31
  have r39 := r38.ap r34 columnLane
  have r40 := (lanes.matching).use s13
  have d41 := columnLane.fn Domain.logic
  have d42 := columnLane.fn d41
  have r43 := r40.ap r20 d42
  have r44 := r43.ap r33 d41
  have r45 := r44.ap r39 Domain.logic
  have r46 := r2.under Nat
  have r47 := r46.under Nat
  have r48 := r47.under Frame
  have r49 := r48.under Frame
  have r50 := r49.under Nat
  have r51 := r50.under Nat
  have r52 := r28.ap r51 d31
  have r53 := r52.ap r14 columnLane
  have r54 := r44.ap r53 Domain.logic
  have r55 := r27.choose r45 r54
  have r56 := Domain.num.all r55
  have r57 := Domain.num.all r56
  have r58 := frames.solve r57 (out:=fun v => implant v.1.1.1.2 v.1.1.2 v.1.2 v.2) (fun v => oneEdit v.1.1.1.2 v.1.1.2 v.1.2 v.2)
  have r59 := frames.lam frames r58
  have d60 := frames.fn frames
  have r61 := Domain.num.lam d60 r59
  have d62 := Domain.num.fn d60
  have r63 := Domain.num.lam d62 r61
  have d64 := Domain.num.fn d62
  have r65 := frames.lam d64 r63
  exact r65.weaken (n:=200) (by decide)

theorem encodeInitial : Source (fun p x y => row (initial p x y)) 340 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := (Fusion.number 0).use s7
  have r10 := r8.test r9
  have r11 := (Fusion.number 1).use s7
  have r12 := r8.test r11
  have r13 := (Fusion.number 2).use s7
  have r14 := r8.test r13
  have r15 := r6.under Nat
  have r16 := r14.choose r15 r9
  have r17 := r4.under Nat
  have r18 := r17.under Nat
  have r19 := r12.choose r18 r16
  have r20 := r2.under Nat
  have r21 := r20.under Nat
  have r22 := r21.under Nat
  have r23 := r10.choose r22 r19
  have r24 := freshLane.use s7
  have r25 := r24.ap r23 columnLane
  have r26 := Domain.num.lam columnLane r25
  have d27 := Domain.num.fn columnLane
  have r28 := Domain.num.lam d27 r26
  have d29 := Domain.num.fn d27
  have r30 := Domain.num.lam d29 r28
  have d31 := Domain.num.fn d29
  have r32 := Domain.num.lam d31 r30
  refine Hit.weaken (Hit.eqn r32 ?_) (by decide)
  intro _;funext a b c i;apply columnEq.mpr;intro d
  cases d with
  | zero =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j+3 => rfl
  | succ d => rfl

theorem initialReady : Source initial 340 := encodeInitial.relabel rfl
end
end Fusion.Bridge

/- FusionProjection -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem projects (d : Nat) (x : Lane d) : ∃ t : Frame, t d 0 = x :=
  ⟨setPort (Canopy.initial 0 0 0) d 0 x,by simp [setPort]⟩

theorem projectAcc {A B : Type} (p : B → A) (e : ∀ x, ∃ y, p y = x)
    (r : A → A → Prop) (v : B) :
    Acc (fun y x => r (p y) (p x)) v ↔ Acc r (p v) := by
  constructor
  · intro h
    induction h with
    | intro v _ ih =>
      apply Acc.intro
      intro x u
      obtain ⟨t,rfl⟩ := e x
      exact ih t u
  suffices f : ∀ x, Acc r x → ∀ y, p y = x → Acc (fun y x => r (p y) (p x)) y from
    fun h => f _ h v rfl
  intro x h
  induction h with
  | intro x _ ih =>
    rintro y rfl
    exact Acc.intro _ fun t q => ih _ q _ rfl

def hidden (g : Frame → Prop) (d i : Nat) (s : Frame) :=
  ∃ x : Frame, g (implant s d i x)

theorem hiddenTest (g : Frame → Prop) (d i : Nat) (s : Frame) :
    hidden g d i s ↔ ∃ x, g (setPort s d i x) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,h⟩
  rintro ⟨x,h⟩
  obtain ⟨v,rfl⟩ := projects d x
  exact ⟨v,h⟩

def accessible (g : Frame → Prop) (d i j k : Nat) (s : Frame) :=
  ∃ v, agree d (row s k) (row v 0) ∧
    Acc (fun y x => g (implant (implant s d i x) d j y)) v

theorem accessibleTest (g : Frame → Prop) (d i j k : Nat) (s : Frame) :
    accessible g d i j k s ↔ Acc (fun y x => g (setPort (setPort s d i x) d j y)) (s d k) := by
  let r (y x : Lane d) := g (setPort (setPort s d i x) d j y)
  have e := projectAcc (fun x : Frame => x d 0) (projects d) r
  constructor
  · rintro ⟨v,a,h⟩
    change s d k = v d 0 at a
    rw [a]
    exact (e v).mp h
  intro h
  obtain ⟨v,a⟩ := projects d (s d k)
  exact ⟨v,a.symm,(e v).mpr (a.symm ▸ (show Acc r (s d k) from h))⟩
end
end Fusion.Bridge

/- FusionWiring -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem hiddenReady : Source hidden 300 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Frame → Prop)
  have r2 := here s (Frame → Prop)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Frame
  have r8 := here s5 Frame
  let s9 := push s7 Frame
  have r10 := here s7 Frame
  have r11 := implantReady.use s9
  have r12 := r8.under Frame
  have d13 := frames.fn frames
  have d14 := Domain.num.fn d13
  have d15 := Domain.num.fn d14
  have r16 := r11.ap r12 d15
  have r17 := r4.under Nat
  have r18 := r17.under Frame
  have r19 := r18.under Frame
  have r20 := r16.ap r19 d14
  have r21 := r6.under Frame
  have r22 := r21.under Frame
  have r23 := r20.ap r22 d13
  have r24 := r23.ap r10 frames
  have r25 := r2.under Nat
  have r26 := r25.under Nat
  have r27 := r26.under Frame
  have r28 := r27.under Frame
  have r29 := r28.ap r24 Domain.logic
  have r30 := frames.some r29
  have r31 := frames.lam Domain.logic r30
  have d32 := frames.fn Domain.logic
  have r33 := Domain.num.lam d32 r31
  have d34 := Domain.num.fn d32
  have r35 := Domain.num.lam d34 r33
  have d36 := Domain.num.fn d34
  have r37 := d32.lam d36 r35
  exact r37.weaken (n:=300) (by decide)

theorem accessTestReady : Source accessible 400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Frame → Prop)
  have r2 := here s (Frame → Prop)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  let s11 := push s9 Frame
  have r12 := here s9 Frame
  let s13 := push s11 Frame
  have r14 := here s11 Frame
  have r15 := rows.use s13
  have r16 := r12.under Frame
  have d17 := Domain.num.fn columnLane
  have r18 := r15.ap r16 d17
  have r19 := r10.under Frame
  have r20 := r19.under Frame
  have r21 := r18.ap r20 columnLane
  have r22 := (Fusion.number 0).use s13
  have r23 := r15.ap r14 d17
  have r24 := r23.ap r22 columnLane
  have r25 := (lanes.matching).use s13
  have r26 := r4.under Nat
  have r27 := r26.under Nat
  have r28 := r27.under Nat
  have r29 := r28.under Frame
  have r30 := r29.under Frame
  have d31 := columnLane.fn Domain.logic
  have d32 := columnLane.fn d31
  have r33 := r25.ap r30 d32
  have r34 := r33.ap r21 d31
  have r35 := r34.ap r24 Domain.logic
  let s36 := push s13 Frame
  have r37 := here s13 Frame
  let s38 := push s36 Frame
  have r39 := here s36 Frame
  have r40 := implantReady.use s38
  have r41 := r16.under Frame
  have r42 := r41.under Frame
  have d43 := frames.fn frames
  have d44 := Domain.num.fn d43
  have d45 := Domain.num.fn d44
  have r46 := r40.ap r42 d45
  have r47 := r30.under Frame
  have r48 := r47.under Frame
  have r49 := r46.ap r48 d44
  have r50 := r6.under Nat
  have r51 := r50.under Nat
  have r52 := r51.under Frame
  have r53 := r52.under Frame
  have r54 := r53.under Frame
  have r55 := r54.under Frame
  have r56 := r49.ap r55 d43
  have r57 := r56.ap r39 frames
  have r58 := r40.ap r57 d45
  have r59 := r58.ap r48 d44
  have r60 := r8.under Nat
  have r61 := r60.under Frame
  have r62 := r61.under Frame
  have r63 := r62.under Frame
  have r64 := r63.under Frame
  have r65 := r59.ap r64 d43
  have r66 := r37.under Frame
  have r67 := r65.ap r66 frames
  have r68 := r2.under Nat
  have r69 := r68.under Nat
  have r70 := r69.under Nat
  have r71 := r70.under Nat
  have r72 := r71.under Frame
  have r73 := r72.under Frame
  have r74 := r73.under Frame
  have r75 := r74.under Frame
  have r76 := r75.ap r67 Domain.logic
  have r77 := frames.lam Domain.logic r76
  have d78 := frames.fn Domain.logic
  have r79 := frames.lam d78 r77
  have r80 := (accReady frames).use s13
  have r81 := r80.ap r79 d78
  have r82 := r81.ap r14 Domain.logic
  have r83 := r35.both r82
  have r84 := frames.some r83
  have r85 := frames.lam Domain.logic r84
  have r86 := Domain.num.lam d78 r85
  have d87 := Domain.num.fn d78
  have r88 := Domain.num.lam d87 r86
  have d89 := Domain.num.fn d87
  have r90 := Domain.num.lam d89 r88
  have d91 := Domain.num.fn d89
  have r92 := Domain.num.lam d91 r90
  have d93 := Domain.num.fn d91
  have r94 := d78.lam d93 r92
  exact r94.weaken (n:=400) (by decide)

def obeys (u : Scale) (g : Net → Frame → Prop) :=
  (∀ d i j s, g (.equal d i j) s ↔ agree d (row s i) (row s j)) ∧
  (∀ d f i j s, g (.apply d f i j) s ↔ acts useLane d (row s f) (row s i) (row s j)) ∧
  (∀ i j s, g (.after i j) s ↔ natWire s i + 1 = natWire s j) ∧
  (∀ i j k s, g (.sum i j k) s ↔ natWire s i + natWire s j = natWire s k) ∧
  (∀ i j k s, g (.product i j k) s ↔ natWire s i * natWire s j = natWire s k) ∧
  (∀ i j s, g (.probe i j) s ↔ u (natWire s i) = natWire s j) ∧
  (∀ p q s, g (.deny p q) s ↔ ¬ (g p s ∧ g q s)) ∧
  (∀ d i p s, g (.hide d i p) s ↔ hidden (g p) d i s) ∧
  (∀ d i j k p s, g (.access d i j k p) s ↔ accessible (g p) d i j k s)

theorem signalRules (u : Scale) (g : Net → Frame → Prop) :
    obeys u g ↔ g = signal u := by
  constructor
  · rintro ⟨a,b,c,d,e,f,h,t,w⟩
    funext p
    induction p with
    | equal j i k => exact funext fun s => propext (a j i k s)
    | apply i j k l => exact funext fun s => propext (b i j k l s)
    | after i j => exact funext fun s => propext (c i j s)
    | sum i j k => exact funext fun s => propext (d i j k s)
    | product i j k => exact funext fun s => propext (e i j k s)
    | probe i j => exact funext fun s => propext (f i j s)
    | deny p q m n =>
      funext s
      apply propext
      rw [h,m,n,signal]
    | hide j i p m =>
      funext s
      apply propext
      rw [t,m,hiddenTest,signal]
    | access l i j k p m =>
      funext s
      apply propext
      rw [w,m,accessibleTest,signal]
  rintro rfl
  exact ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
    fun d i p s => (hiddenTest (signal u p) d i s).symm,
    fun d i j k p s => (accessibleTest (signal u p) d i j k s).symm⟩

theorem obeysReady : Source obeys 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 (Net → (Frame → Prop))
  have r4 := here s1 (Net → (Frame → Prop))
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  let s11 := push s9 Frame
  have r12 := here s9 Frame
  have r13 := equalReady.use s11
  have r14 := r6.under Nat
  have r15 := r14.under Nat
  have r16 := r15.under Frame
  have d17 := Domain.num.fn net
  have d18 := Domain.num.fn d17
  have r19 := r13.ap r16 d18
  have r20 := r8.under Nat
  have r21 := r20.under Frame
  have r22 := r19.ap r21 d17
  have r23 := r10.under Frame
  have r24 := r22.ap r23 net
  have r25 := r4.under Nat
  have r26 := r25.under Nat
  have r27 := r26.under Nat
  have r28 := r27.under Frame
  have d29 := frames.fn Domain.logic
  have r30 := r28.ap r24 d29
  have r31 := r30.ap r12 Domain.logic
  have r32 := rows.use s11
  have d33 := Domain.num.fn columnLane
  have r34 := r32.ap r12 d33
  have r35 := r34.ap r21 columnLane
  have r36 := r34.ap r23 columnLane
  have r37 := (lanes.matching).use s11
  have d38 := columnLane.fn Domain.logic
  have d39 := columnLane.fn d38
  have r40 := r37.ap r16 d39
  have r41 := r40.ap r35 d38
  have r42 := r41.ap r36 Domain.logic
  have r43 := r31.iff r42
  have r44 := frames.all r43
  have r45 := Domain.num.all r44
  have r46 := Domain.num.all r45
  have r47 := Domain.num.all r46
  let s48 := push s9 Nat
  have r49 := here s9 Nat
  let s50 := push s48 Frame
  have r51 := here s48 Frame
  have r52 := applyReady.use s50
  have r53 := r15.under Nat
  have r54 := r53.under Frame
  have d55 := Domain.num.fn d18
  have r56 := r52.ap r54 d55
  have r57 := r20.under Nat
  have r58 := r57.under Frame
  have r59 := r56.ap r58 d18
  have r60 := r10.under Nat
  have r61 := r60.under Frame
  have r62 := r59.ap r61 d17
  have r63 := r49.under Frame
  have r64 := r62.ap r63 net
  have r65 := r27.under Nat
  have r66 := r65.under Frame
  have r67 := r66.ap r64 d29
  have r68 := r67.ap r51 Domain.logic
  have r69 := rows.use s50
  have r70 := r69.ap r51 d33
  have r71 := r70.ap r58 columnLane
  have r72 := r70.ap r61 columnLane
  have r73 := r70.ap r63 columnLane
  have r74 := wireAction.use s50
  have d75 := columnLane.fn d39
  have r76 := r74.ap r54 d75
  have r77 := r76.ap r71 d39
  have r78 := r77.ap r72 d38
  have r79 := r78.ap r73 Domain.logic
  have r80 := r68.iff r79
  have r81 := frames.all r80
  have r82 := Domain.num.all r81
  have r83 := Domain.num.all r82
  have r84 := Domain.num.all r83
  have r85 := Domain.num.all r84
  let s86 := push s7 Frame
  have r87 := here s7 Frame
  have r88 := afterReady.use s86
  have r89 := r14.under Frame
  have r90 := r88.ap r89 d17
  have r91 := r8.under Frame
  have r92 := r90.ap r91 net
  have r93 := r26.under Frame
  have r94 := r93.ap r92 d29
  have r95 := r94.ap r87 Domain.logic
  have r96 := rows.use s86
  have r97 := r96.ap r87 d33
  have r98 := r97.ap r89 columnLane
  have r99 := wireBase.use s86
  have r100 := r99.ap r98 Domain.num
  have r101 := r100.advance
  have r102 := r97.ap r91 columnLane
  have r103 := r99.ap r102 Domain.num
  have r104 := r101.test r103
  have r105 := r95.iff r104
  have r106 := frames.all r105
  have r107 := Domain.num.all r106
  have r108 := Domain.num.all r107
  have r109 := sumReady.use s11
  have r110 := r109.ap r16 d18
  have r111 := r110.ap r21 d17
  have r112 := r111.ap r23 net
  have r113 := r28.ap r112 d29
  have r114 := r113.ap r12 Domain.logic
  have r115 := r34.ap r16 columnLane
  have r116 := wireBase.use s11
  have r117 := r116.ap r115 Domain.num
  have r118 := r116.ap r35 Domain.num
  have r119 := (supplied in5_0).use s11
  have d120 := Domain.num.fn Domain.num
  have r121 := r119.ap r117 d120
  have r122 := r121.ap r118 Domain.num
  have r123 := r116.ap r36 Domain.num
  have r124 := r122.test r123
  have r125 := r114.iff r124
  have r126 := frames.all r125
  have r127 := Domain.num.all r126
  have r128 := Domain.num.all r127
  have r129 := Domain.num.all r128
  have r130 := productReady.use s11
  have r131 := r130.ap r16 d18
  have r132 := r131.ap r21 d17
  have r133 := r132.ap r23 net
  have r134 := r28.ap r133 d29
  have r135 := r134.ap r12 Domain.logic
  have r136 := (supplied in5_2).use s11
  have r137 := r136.ap r117 d120
  have r138 := r137.ap r118 Domain.num
  have r139 := r138.test r123
  have r140 := r135.iff r139
  have r141 := frames.all r140
  have r142 := Domain.num.all r141
  have r143 := Domain.num.all r142
  have r144 := Domain.num.all r143
  have r145 := probeReady.use s86
  have r146 := r145.ap r89 d17
  have r147 := r146.ap r91 net
  have r148 := r93.ap r147 d29
  have r149 := r148.ap r87 Domain.logic
  have r150 := r2.under (Net → (Frame → Prop))
  have r151 := r150.under Nat
  have r152 := r151.under Nat
  have r153 := r152.under Frame
  have r154 := r153.ap r100 Domain.num
  have r155 := r154.test r103
  have r156 := r149.iff r155
  have r157 := frames.all r156
  have r158 := Domain.num.all r157
  have r159 := Domain.num.all r158
  let s160 := push s3 Net
  have r161 := here s3 Net
  let s162 := push s160 Net
  have r163 := here s160 Net
  let s164 := push s162 Frame
  have r165 := here s162 Frame
  have r166 := deny.use s164
  have r167 := r161.under Net
  have r168 := r167.under Frame
  have d169 := net.fn net
  have r170 := r166.ap r168 d169
  have r171 := r163.under Frame
  have r172 := r170.ap r171 net
  have r173 := r4.under Net
  have r174 := r173.under Net
  have r175 := r174.under Frame
  have r176 := r175.ap r172 d29
  have r177 := r176.ap r165 Domain.logic
  have r178 := r175.ap r168 d29
  have r179 := r178.ap r165 Domain.logic
  have r180 := r175.ap r171 d29
  have r181 := r180.ap r165 Domain.logic
  have r182 := r179.both r181
  have r183 := r182.neg
  have r184 := r177.iff r183
  have r185 := frames.all r184
  have r186 := net.all r185
  have r187 := net.all r186
  let s188 := push s7 Net
  have r189 := here s7 Net
  let s190 := push s188 Frame
  have r191 := here s188 Frame
  have r192 := hideReady.use s190
  have r193 := r14.under Net
  have r194 := r193.under Frame
  have d195 := Domain.num.fn d169
  have r196 := r192.ap r194 d195
  have r197 := r8.under Net
  have r198 := r197.under Frame
  have r199 := r196.ap r198 d169
  have r200 := r189.under Frame
  have r201 := r199.ap r200 net
  have r202 := r26.under Net
  have r203 := r202.under Frame
  have r204 := r203.ap r201 d29
  have r205 := r204.ap r191 Domain.logic
  have r206 := r203.ap r200 d29
  have r207 := hiddenReady.use s190
  have d208 := Domain.num.fn d29
  have d209 := Domain.num.fn d208
  have r210 := r207.ap r206 d209
  have r211 := r210.ap r194 d208
  have r212 := r211.ap r198 d29
  have r213 := r212.ap r191 Domain.logic
  have r214 := r205.iff r213
  have r215 := frames.all r214
  have r216 := net.all r215
  have r217 := Domain.num.all r216
  have r218 := Domain.num.all r217
  let s219 := push s48 Net
  have r220 := here s48 Net
  let s221 := push s219 Frame
  have r222 := here s219 Frame
  have r223 := accessReady.use s221
  have r224 := r53.under Net
  have r225 := r224.under Frame
  have d226 := Domain.num.fn d195
  have d227 := Domain.num.fn d226
  have r228 := r223.ap r225 d227
  have r229 := r57.under Net
  have r230 := r229.under Frame
  have r231 := r228.ap r230 d226
  have r232 := r60.under Net
  have r233 := r232.under Frame
  have r234 := r231.ap r233 d195
  have r235 := r49.under Net
  have r236 := r235.under Frame
  have r237 := r234.ap r236 d169
  have r238 := r220.under Frame
  have r239 := r237.ap r238 net
  have r240 := r65.under Net
  have r241 := r240.under Frame
  have r242 := r241.ap r239 d29
  have r243 := r242.ap r222 Domain.logic
  have r244 := r241.ap r238 d29
  have r245 := accessTestReady.use s221
  have d246 := Domain.num.fn d209
  have d247 := Domain.num.fn d246
  have r248 := r245.ap r244 d247
  have r249 := r248.ap r225 d246
  have r250 := r249.ap r230 d209
  have r251 := r250.ap r233 d208
  have r252 := r251.ap r236 d29
  have r253 := r252.ap r222 Domain.logic
  have r254 := r243.iff r253
  have r255 := frames.all r254
  have r256 := net.all r255
  have r257 := Domain.num.all r256
  have r258 := Domain.num.all r257
  have r259 := Domain.num.all r258
  have r260 := Domain.num.all r259
  have r261 := r218.both r260
  have r262 := r187.both r261
  have r263 := r159.both r262
  have r264 := r144.both r263
  have r265 := r129.both r264
  have r266 := r108.both r265
  have r267 := r85.both r266
  have r268 := r47.both r267
  have d269 := net.fn d29
  have r270 := d269.lam Domain.logic r268
  have d271 := d269.fn Domain.logic
  have r272 := d120.lam d271 r270
  exact r272.weaken (n:=800) (by decide)

theorem signalReady : Source signal 900 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 (Net → (Frame → Prop))
  have r4 := here s1 (Net → (Frame → Prop))
  have r5 := obeysReady.use s3
  have r6 := r2.under (Net → (Frame → Prop))
  have d7 := frames.fn Domain.logic
  have d8 := net.fn d7
  have d9 := d8.fn Domain.logic
  have r10 := r5.ap r6 d9
  have r11 := r10.ap r4 Domain.logic
  have r12 := d8.solve r11 (out:=fun i => signal i.2) (fun i => signalRules i.2)
  have d13 := Domain.num.fn Domain.num
  have r14 := d13.lam d8 r12
  exact r14.weaken (n:=900) (by decide)
end
end Fusion.Bridge

/- FusionReflection -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem edgesReady : Source edges 1100 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Net
  have r4 := here s1 Net
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  have r11 := initialReady.use s9
  have r12 := r6.under Nat
  have r13 := r12.under Nat
  have d14 := Domain.num.fn frames
  have d15 := Domain.num.fn d14
  have r16 := r11.ap r13 d15
  have r17 := r16.ap r10 d14
  have r18 := r8.under Nat
  have r19 := r17.ap r18 frames
  have r20 := signalReady.use s9
  have r21 := r2.under Net
  have r22 := r21.under Nat
  have r23 := r22.under Nat
  have r24 := r23.under Nat
  have d25 := frames.fn Domain.logic
  have d26 := net.fn d25
  have r27 := r20.ap r24 d26
  have r28 := r4.under Nat
  have r29 := r28.under Nat
  have r30 := r29.under Nat
  have r31 := r27.ap r30 d25
  have r32 := r31.ap r19 Domain.logic
  have r33 := Domain.num.lam Domain.logic r32
  have d34 := Domain.num.fn Domain.logic
  have r35 := Domain.num.lam d34 r33
  have d36 := Domain.num.fn d34
  have r37 := Domain.num.lam d36 r35
  have d38 := Domain.num.fn d36
  have r39 := net.lam d38 r37
  have d40 := Domain.num.fn Domain.num
  have d41 := net.fn d38
  have r42 := d40.lam d41 r39
  exact r42.weaken (n:=1100) (by decide)

theorem forestReady : Source forest 1300 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := plugReady.use s5
  have r8 := r4.under Nat
  have r9 := r7.ap r8 net
  have r10 := edgesReady.use s5
  have r11 := r2.under Nat
  have r12 := r11.under Nat
  have d13 := Domain.num.fn Domain.logic
  have d14 := Domain.num.fn d13
  have d15 := Domain.num.fn d14
  have d16 := net.fn d15
  have r17 := r10.ap r12 d16
  have r18 := r17.ap r9 d15
  have r19 := r18.ap r6 d14
  have r20 := descentReady.use s5
  have d21 := Domain.num.fn tree
  have r22 := r20.ap r19 d21
  have r23 := fork.use s5
  have r24 := r23.ap r22 tree
  have r25 := Domain.num.lam tree r24
  have r26 := fork.use s3
  have r27 := r26.ap r25 tree
  have r28 := Domain.num.lam tree r27
  have d29 := Domain.num.fn Domain.num
  have r30 := d29.lam d21 r28
  exact r30.weaken (n:=1300) (by decide)

theorem reflectReady : Source reflect 1500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  have r5 := runReady.use s3
  have r6 := r2.under Tree
  have d7 := Domain.num.fn Domain.num
  have d8 := tree.fn d7
  have r9 := r5.ap r6 d8
  have r10 := r9.ap r4 d7
  have r11 := forestReady.use s3
  have d12 := Domain.num.fn tree
  have r13 := r11.ap r10 d12
  have r14 := (leadReady tree).use s3
  have d15 := d12.fn d12
  have r16 := r14.ap r4 d15
  have r17 := r16.ap r13 d12
  have r18 := fork.use s3
  have r19 := r18.ap r17 tree
  have r20 := tree.lam tree r19
  have d21 := tree.fn tree
  have r22 := d7.lam d21 r20
  exact r22.weaken (n:=1500) (by decide)
end
end Fusion.Bridge

/- FusionDescentLaws -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

/-- Apply adjacent fields, simultaneously at all levels. -/
def slide (a b : Tower) : Tower := ⟨fun d => a.val (d+1) (b.val d)⟩

theorem slides (a b v : Tower) : (∀ d, acts useTier d a b v) ↔ v = slide a b :=
  ⟨fun h => columnEq.mpr (fun i => (h i).symm),fun h i => (columnEq.mp h i).symm⟩

def seeded (t : Tree) : Tower := ⟨fun | 0 => t | _+1 => id⟩

def root (x : Tower) : Tree := x.val 0

theorem seededRule (t : Tree) (v : Tower) :
    (root v = t ∧ ∀ d x, acts useTier d v x x) ↔ v = seeded t := by
  constructor
  · rintro ⟨a,b⟩
    apply columnEq.mpr
    intro i
    cases i with
    | zero => exact a
    | succ d =>
      funext x
      obtain ⟨c,rfl⟩ := anyCell v d x
      exact b d c
  rintro rfl
  exact ⟨rfl,fun _ _ => rfl⟩

theorem seed_idle (d) : (seeded Tree.tip).val d = idle d := by cases d <;> rfl

def spread (f : Nat → Tower) : Tower :=
  ⟨fun d => fan d (fun i => (f i).val d)⟩

def spreads (g : (Nat → Tower) → Tower) :=
  ∀ f, root (g f) = Tree.fork (fun i => root (f i)) ∧
    ∀ x, slide (g f) x = g (fun i => slide (f i) x)

theorem spreadRule (g : (Nat → Tower) → Tower) :
    spreads g ↔ g = spread := by
  constructor
  · intro h
    funext f
    apply columnEq.mpr
    intro d
    induction d generalizing f with
    | zero => exact (h f).1
    | succ d ih =>
      funext x
      obtain ⟨v,rfl⟩ := anyCell (g f) d x
      exact (columnEq.mp ((h f).2 v) d).trans (ih (fun i => slide (f i) v))
  rintro rfl
  exact fun _ => ⟨rfl,fun _ => rfl⟩

/-- Evaluate each component through smaller levels. -/
def down (x : Tower) : Nat → Tower → Tree
  | 0, v => root v
  | k+1, v => down x k (slide v x)

theorem readGauge (d : Nat) (v : Tower) :
    down (seeded .tip) d v = gauge d (v.val d) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [down,ih]
    change gauge d (v.val (d+1) ((seeded .tip).val d)) = _
    rw [seed_idle]
    rfl

def voyage (f x : Tower) : Tree → Tower :=
  fold (slide f x) (fun r => slide f (spread (ahead x r)))

theorem voyageAt (f x : Tower) (t : Tree) (d : Nat) :
    (voyage f x t).val d = march d (f.val (d+1)) (x.val d) t := by
  induction t with
  | tip => rfl
  | fork t ih =>
    change f.val (d+1) (fan d (fun i => (ahead x (fun j => voyage f x (t j)) i).val d)) =
      f.val (d+1) (fan d (ahead (x.val d)
        (fun j => march d (f.val (d+1)) (x.val d) (t j))))
    apply congrArg (f.val (d+1))
    apply congrArg (fan d)
    funext i
    cases i with
    | zero => rfl
    | succ j => exact ih j

def successive (d : Nat) (f x : Tower) : Nat → Tower
  | 0 => slide f x
  | i+1 =>
    let y := successive d f x i
    voyage f y (down (seeded .tip) d y)

theorem successiveAt (d : Nat) (f x : Tower) (i : Nat) :
    (successive d f x i).val d = orbit d (f.val (d+1)) (x.val d) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [successive,voyageAt,readGauge,ih,orbit]
end
end Fusion.Bridge

/- FusionCrown -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

def launches (u : Jump) : Tower :=
  ⟨fun | 0 => (Tree.tip : Tree) | d+1 => start u d⟩

def starts (u : Jump) (a : Tower) :=
  root a = Tree.tip ∧
  (∀ x, root (slide a x) = u (root x)) ∧
  ∀ d f x, agree d (slide (slide a f) x) (spread (successive d f x))

theorem nextLaunch (u : Jump) (d : Nat) (f x : Tower) :
    agree d (slide (slide (launches u) f) x) (spread (successive d f x)) := by
  change fan d (orbit d (f.val (d+1)) (x.val d)) =
    fan d (fun i => (successive d f x i).val d)
  exact congrArg (fan d) (funext fun i => (successiveAt _ _ _ i).symm)

theorem startsRule (u : Jump) (a : Tower) : starts u a ↔ a = launches u := by
  constructor
  · rintro ⟨r,h,t⟩
    apply columnEq.mpr
    intro k
    match k with
    | 0 => exact r
    | 1 =>
      funext x
      obtain ⟨v,rfl⟩ := anyCell a 0 x
      exact h v
    | d+2 =>
      funext f x
      obtain ⟨v,rfl⟩ := anyCell a (d+1) f
      obtain ⟨w,rfl⟩ := anyCell a d x
      exact (t d v w).trans (nextLaunch u d v w).symm
  rintro rfl
  exact ⟨rfl,fun _ => rfl,nextLaunch u⟩

def cascadeAt (x : Tower) (z : Tower → Tree) : Nat → Tower → Tree
  | 0, v => z v
  | k+1, v => cascadeAt x z k (slide v x)

theorem toBottom (x : Tower) : cascadeAt x root = down x := by
  funext k v
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact ih (slide v x)

def useSeries (u : Jump) (x : Tree) :=
  cascadeAt (launches u) (fun v => root (slide v (seeded x)))

theorem seriesAt (u : Jump) (x : Tree) (d : Nat) (v : Tower) :
    useSeries u x d v = useAt u x (d+1) (v.val (d+1)) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih => exact ih (slide v (launches u))

theorem seriesLevel (u : Jump) (x : Tree) (d : Nat) :
    useSeries u x d (launches u) = level u x d :=
  seriesAt u x d (launches u)
end
end Fusion.Bridge

/- FusionStack -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem slideReady : Source slide 140 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  let s5 := push s3 Tower
  have r6 := here s3 Tower
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := towerAction.use s7
  have d10 := columnTier.fn Domain.logic
  have d11 := columnTier.fn d10
  have d12 := columnTier.fn d11
  have r13 := r9.ap r8 d12
  have r14 := r2.under Tower
  have r15 := r14.under Tower
  have r16 := r15.under Nat
  have r17 := r13.ap r16 d11
  have r18 := r4.under Tower
  have r19 := r18.under Nat
  have r20 := r17.ap r19 d10
  have r21 := r6.under Nat
  have r22 := r20.ap r21 Domain.logic
  have r23 := Domain.num.all r22
  have r24 := columnTier.solve r23 (out:=fun j => slide j.1.2 j.2) (fun j => slides j.1.2 j.2)
  have r25 := columnTier.lam columnTier r24
  have d26 := columnTier.fn columnTier
  have r27 := columnTier.lam d26 r25
  exact r27.weaken (n:=140) (by decide)

theorem seedReady : Source seeded 140 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tree
  have r2 := here s Tree
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := rootBase.use s3
  have r6 := r5.ap r4 tree
  have r7 := r2.under Tower
  have r8 := r6.test r7
  let s9 := push s3 Nat
  have r10 := here s3 Nat
  let s11 := push s9 Tower
  have r12 := here s9 Tower
  have r13 := towerAction.use s11
  have r14 := r10.under Tower
  have d15 := columnTier.fn Domain.logic
  have d16 := columnTier.fn d15
  have d17 := columnTier.fn d16
  have r18 := r13.ap r14 d17
  have r19 := r4.under Nat
  have r20 := r19.under Tower
  have r21 := r18.ap r20 d16
  have r22 := r21.ap r12 d15
  have r23 := r22.ap r12 Domain.logic
  have r24 := columnTier.all r23
  have r25 := Domain.num.all r24
  have r26 := r8.both r25
  have r27 := columnTier.solve r26 (out:=fun i => seeded i.2) (fun i => seededRule i.2)
  have r28 := tree.lam columnTier r27
  exact r28.weaken (n:=140) (by decide)

theorem spreadsReady : Source spreads 280 := by
  intro α β
  let s := openLab α β
  let s1 := push s ((Nat → Tower) → Tower)
  have r2 := here s ((Nat → Tower) → Tower)
  let s3 := push s1 (Nat → Tower)
  have r4 := here s1 (Nat → Tower)
  have r5 := r2.under (Nat → Tower)
  have r6 := r5.ap r4 columnTier
  have r7 := rootBase.use s3
  have r8 := r7.ap r6 tree
  let s9 := push s3 Nat
  have r10 := here s3 Nat
  have r11 := r4.under Nat
  have r12 := r11.ap r10 columnTier
  have r13 := rootBase.use s9
  have r14 := r13.ap r12 tree
  have r15 := Domain.num.lam tree r14
  have r16 := fork.use s3
  have r17 := r16.ap r15 tree
  have r18 := r8.test r17
  let s19 := push s3 Tower
  have r20 := here s3 Tower
  have r21 := r5.under Tower
  have r22 := r4.under Tower
  have r23 := r21.ap r22 columnTier
  have r24 := slideReady.use s19
  have d25 := columnTier.fn columnTier
  have r26 := r24.ap r23 d25
  have r27 := r26.ap r20 columnTier
  let s28 := push s19 Nat
  have r29 := here s19 Nat
  have r30 := r22.under Nat
  have r31 := r30.ap r29 columnTier
  have r32 := slideReady.use s28
  have r33 := r32.ap r31 d25
  have r34 := r20.under Nat
  have r35 := r33.ap r34 columnTier
  have r36 := Domain.num.lam columnTier r35
  have r37 := r21.ap r36 columnTier
  have r38 := r27.test r37
  have r39 := columnTier.all r38
  have r40 := r18.both r39
  have d41 := Domain.num.fn columnTier
  have r42 := d41.all r40
  have d43 := d41.fn columnTier
  have r44 := d43.lam Domain.logic r42
  exact r44.weaken (n:=280) (by decide)

theorem spreadReady : Source spread 300 := by
  have d := (Domain.num.fn columnTier).fn columnTier
  exact (d.cutoff spreadsReady spreadRule).weaken (n:=300) (by decide)

theorem cascadeReady : Source cascadeAt 360 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  let s3 := push s1 (Tower → Tree)
  have r4 := here s1 (Tower → Tree)
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  let s7 := push s5 Nat
  let s9 := push s7 (Tower → Tree)
  have r10 := here s7 (Tower → Tree)
  let s11 := push s9 Tower
  have r12 := here s9 Tower
  have r13 := slideReady.use s11
  have d14 := columnTier.fn columnTier
  have r15 := r13.ap r12 d14
  have r16 := r2.under (Tower → Tree)
  have r17 := r16.under Nat
  have r18 := r17.under Nat
  have r19 := r18.under (Tower → Tree)
  have r20 := r19.under Tower
  have r21 := r15.ap r20 columnTier
  have r22 := r10.under Tower
  have r23 := r22.ap r21 tree
  have r24 := columnTier.lam tree r23
  have d25 := columnTier.fn tree
  have r26 := d25.lam d25 r24
  have d27 := d25.fn d25
  have r28 := Domain.num.lam d27 r26
  have r29 := r4.under Nat
  have r30 := r6.iterate r29 r28 d25 (fun i => cascadeAt i.1.1.2 i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r31 := Domain.num.lam d25 r30
  have d32 := Domain.num.fn d25
  have r33 := d25.lam d32 r31
  have d34 := d25.fn d32
  have r35 := columnTier.lam d34 r33
  exact r35.weaken (n:=360) (by decide)

theorem downReady : Source down 450 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  have r3 := rootBase.use s1
  have r4 := cascadeReady.use s1
  have d5 := columnTier.fn tree
  have d6 := Domain.num.fn d5
  have d7 := d5.fn d6
  have r8 := r4.ap r2 d7
  have r9 := r8.ap r3 d6
  have r10 := columnTier.lam d6 r9
  refine Hit.weaken (Hit.eqn r10 ?_) (by decide)
  intro _;funext x;exact toBottom x

theorem voyageReady : Source voyage 470 := by
  intro α β
  let s := openLab α β
  let s1 := push s Tower
  have r2 := here s Tower
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := slideReady.use s3
  have r6 := r2.under Tower
  have d7 := columnTier.fn columnTier
  have r8 := r5.ap r6 d7
  have r9 := r8.ap r4 columnTier
  let s10 := push s3 (Nat → Tower)
  have r11 := here s3 (Nat → Tower)
  have r12 := (leadReady columnTier).use s10
  have r13 := r4.under (Nat → Tower)
  have d14 := Domain.num.fn columnTier
  have d15 := d14.fn d14
  have r16 := r12.ap r13 d15
  have r17 := r16.ap r11 d14
  have r18 := spreadReady.use s10
  have r19 := r18.ap r17 columnTier
  have r20 := slideReady.use s10
  have r21 := r6.under (Nat → Tower)
  have r22 := r20.ap r21 d7
  have r23 := r22.ap r19 columnTier
  have r24 := d14.lam columnTier r23
  have r25 := (foldReady columnTier).use s3
  have d26 := d14.fn columnTier
  have d27 := tree.fn columnTier
  have d28 := d26.fn d27
  have r29 := r25.ap r9 d28
  have r30 := r29.ap r24 d27
  have r31 := columnTier.lam d27 r30
  have d32 := columnTier.fn d27
  have r33 := columnTier.lam d32 r31
  exact r33.weaken (n:=470) (by decide)

theorem successiveReady : Source successive 1100 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  let s5 := push s3 Tower
  have r6 := here s3 Tower
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  let s9 := push s7 Nat
  let s11 := push s9 Tower
  have r12 := here s9 Tower
  have r13 := tip.use s11
  have r14 := seedReady.use s11
  have r15 := r14.ap r13 columnTier
  have r16 := downReady.use s11
  have d17 := columnTier.fn tree
  have d18 := Domain.num.fn d17
  have r19 := r16.ap r15 d18
  have r20 := r2.under Tower
  have r21 := r20.under Tower
  have r22 := r21.under Nat
  have r23 := r22.under Nat
  have r24 := r23.under Tower
  have r25 := r19.ap r24 d17
  have r26 := r25.ap r12 tree
  have r27 := voyageReady.use s11
  have r28 := r4.under Tower
  have r29 := r28.under Nat
  have r30 := r29.under Nat
  have r31 := r30.under Tower
  have d32 := tree.fn columnTier
  have d33 := columnTier.fn d32
  have r34 := r27.ap r31 d33
  have r35 := r34.ap r12 d32
  have r36 := r35.ap r26 columnTier
  have r37 := columnTier.lam columnTier r36
  have d38 := columnTier.fn columnTier
  have r39 := Domain.num.lam d38 r37
  have r40 := slideReady.use s7
  have r41 := r40.ap r29 d38
  have r42 := r6.under Nat
  have r43 := r41.ap r42 columnTier
  have r44 := r8.iterate r43 r39 columnTier (fun i => successive i.1.1.1.2 i.1.1.2 i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r45 := Domain.num.lam columnTier r44
  have d46 := Domain.num.fn columnTier
  have r47 := columnTier.lam d46 r45
  have d48 := columnTier.fn d46
  have r49 := columnTier.lam d48 r47
  have d50 := columnTier.fn d48
  have r51 := Domain.num.lam d50 r49
  exact r51.weaken (n:=1100) (by decide)
end
end Fusion.Bridge

/- FusionSimulation -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem startsReady : Source starts 1200 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := rootBase.use s3
  have r6 := r5.ap r4 tree
  have r7 := tip.use s3
  have r8 := r6.test r7
  let s9 := push s3 Tower
  have r10 := here s3 Tower
  have r11 := slideReady.use s9
  have r12 := r4.under Tower
  have d13 := columnTier.fn columnTier
  have r14 := r11.ap r12 d13
  have r15 := r14.ap r10 columnTier
  have r16 := rootBase.use s9
  have r17 := r16.ap r15 tree
  have r18 := r16.ap r10 tree
  have r19 := r2.under Tower
  have r20 := r19.under Tower
  have r21 := r20.ap r18 tree
  have r22 := r17.test r21
  have r23 := columnTier.all r22
  let s24 := push s3 Nat
  have r25 := here s3 Nat
  let s26 := push s24 Tower
  have r27 := here s24 Tower
  let s28 := push s26 Tower
  have r29 := here s26 Tower
  have r30 := slideReady.use s28
  have r31 := r4.under Nat
  have r32 := r31.under Tower
  have r33 := r32.under Tower
  have r34 := r30.ap r33 d13
  have r35 := r27.under Tower
  have r36 := r34.ap r35 columnTier
  have r37 := r30.ap r36 d13
  have r38 := r37.ap r29 columnTier
  have r39 := successiveReady.use s28
  have r40 := r25.under Tower
  have r41 := r40.under Tower
  have d42 := Domain.num.fn columnTier
  have d43 := columnTier.fn d42
  have d44 := columnTier.fn d43
  have r45 := r39.ap r41 d44
  have r46 := r45.ap r35 d43
  have r47 := r46.ap r29 d42
  have r48 := spreadReady.use s28
  have r49 := r48.ap r47 columnTier
  have r50 := (levels.matching).use s28
  have d51 := columnTier.fn Domain.logic
  have d52 := columnTier.fn d51
  have r53 := r50.ap r41 d52
  have r54 := r53.ap r38 d51
  have r55 := r54.ap r49 Domain.logic
  have r56 := columnTier.all r55
  have r57 := columnTier.all r56
  have r58 := Domain.num.all r57
  have r59 := r23.both r58
  have r60 := r8.both r59
  have r61 := columnTier.lam Domain.logic r60
  have d62 := tree.fn tree
  have r63 := d62.lam d51 r61
  exact r63.weaken (n:=1200) (by decide)

theorem launchesReady : Source launches 1300 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tower
  have r4 := here s1 Tower
  have r5 := startsReady.use s3
  have r6 := r2.under Tower
  have d7 := columnTier.fn Domain.logic
  have r8 := r5.ap r6 d7
  have r9 := r8.ap r4 Domain.logic
  have r10 := columnTier.solve r9 (out:=fun i => launches i.2) (fun i => startsRule i.2)
  have d11 := tree.fn tree
  have r12 := d11.lam columnTier r10
  exact r12.weaken (n:=1300) (by decide)

theorem useReady : Source useSeries 1500 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  have r5 := launchesReady.use s3
  have r6 := r2.under Tree
  have r7 := r5.ap r6 columnTier
  let s8 := push s3 Tower
  have r9 := here s3 Tower
  have r10 := seedReady.use s8
  have r11 := r4.under Tower
  have r12 := r10.ap r11 columnTier
  have r13 := slideReady.use s8
  have d14 := columnTier.fn columnTier
  have r15 := r13.ap r9 d14
  have r16 := r15.ap r12 columnTier
  have r17 := rootBase.use s8
  have r18 := r17.ap r16 tree
  have r19 := columnTier.lam tree r18
  have r20 := cascadeReady.use s3
  have d21 := columnTier.fn tree
  have d22 := Domain.num.fn d21
  have d23 := d21.fn d22
  have r24 := r20.ap r7 d23
  have r25 := r24.ap r19 d22
  have r26 := tree.lam d22 r25
  have d27 := tree.fn tree
  have d28 := tree.fn d22
  have r29 := d27.lam d28 r26
  exact r29.weaken (n:=1500) (by decide)

theorem crownReady : Source crown 1700 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Tree → Tree)
  have r2 := here s (Tree → Tree)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  let s5 := push s3 Nat
  have r6 := here s3 Nat
  have r7 := launchesReady.use s5
  have r8 := r2.under Tree
  have r9 := r8.under Nat
  have r10 := r7.ap r9 columnTier
  have r11 := useReady.use s5
  have d12 := columnTier.fn tree
  have d13 := Domain.num.fn d12
  have d14 := tree.fn d13
  have r15 := r11.ap r9 d14
  have r16 := r4.under Nat
  have r17 := r15.ap r16 d13
  have r18 := r17.ap r6 d12
  have r19 := r18.ap r10 tree
  have r20 := Domain.num.lam tree r19
  have r21 := fork.use s3
  have r22 := r21.ap r20 tree
  have r23 := tree.lam tree r22
  have d24 := tree.fn tree
  have r25 := d24.lam d24 r23
  refine Hit.weaken (Hit.eqn r25 ?_) (by decide)
  intro _;funext u x;exact congrArg Tree.fork (funext (seriesLevel u x))

theorem exploreReady : Source explore 1850 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → ((Tree → Tree) → (Tree → Tree)))
  have r2 := here s (Nat → ((Tree → Tree) → (Tree → Tree)))
  let s3 := push s1 (Tree → Tree)
  have r4 := here s1 (Tree → Tree)
  have r5 := crownReady.use s3
  have d6 := tree.fn tree
  have r7 := r5.ap r4 d6
  let s8 := push s3 Tree
  have r9 := here s3 Tree
  have r10 := r7.under Tree
  have r11 := r10.ap r9 tree
  have r13 := here s8 Nat
  have r14 := r2.under (Tree → Tree)
  have r15 := r14.under Tree
  have r16 := r15.under Nat
  have d17 := d6.fn d6
  have r18 := r16.ap r13 d17
  have r19 := r10.under Nat
  have r20 := r18.ap r19 d6
  have r21 := r9.under Nat
  have r22 := r20.ap r21 tree
  have r23 := Domain.num.lam tree r22
  have r24 := (leadReady tree).use s8
  have d25 := Domain.num.fn tree
  have d26 := d25.fn d25
  have r27 := r24.ap r11 d26
  have r28 := r27.ap r23 d25
  have r29 := fork.use s8
  have r30 := r29.ap r28 tree
  have r31 := tree.lam tree r30
  have r32 := r5.ap r31 d6
  have r33 := d6.lam d6 r32
  have d34 := Domain.num.fn d17
  have r35 := d34.lam d17 r33
  have r36 := crownReady.use s
  have r37 := (foldReady d17).use s
  have d38 := d34.fn d17
  have d39 := tree.fn d17
  have d40 := d38.fn d39
  have r41 := r37.ap r36 d40
  have r42 := r41.ap r35 d39
  exact r42.weaken (n:=1850) (by decide)

theorem excursionReady : Source excursion 2000 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Tree
  have r4 := here s1 Tree
  have r5 := reflectReady.use s3
  have r6 := r2.under Tree
  have d7 := tree.fn tree
  have r8 := r5.ap r6 d7
  have r9 := crownReady.use s3
  have r10 := r9.ap r8 d7
  have r11 := r10.ap r4 tree
  have r12 := exploreReady.use s3
  have d13 := d7.fn d7
  have r14 := r12.ap r11 d13
  have r15 := r14.ap r8 d7
  have r16 := r15.ap r11 tree
  have r17 := tree.lam tree r16
  have d18 := Domain.num.fn Domain.num
  have r19 := d18.lam d7 r17
  exact r19.weaken (n:=2000) (by decide)

theorem stageReady : Source stage 2200 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 Tree
  have r8 := here s5 Tree
  have r9 := excursionReady.use s7
  have r10 := r2.under Nat
  have r11 := r10.under Nat
  have r12 := r11.under Tree
  have d13 := tree.fn tree
  have r14 := r9.ap r12 d13
  have r15 := r14.ap r8 tree
  have r16 := tree.lam tree r15
  have r17 := Domain.num.lam d13 r16
  have r18 := tip.use s3
  have r19 := r4.iterate r18 r17 tree (fun i => stage i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r20 := Domain.num.lam tree r19
  have d21 := Domain.num.fn Domain.num
  have d22 := Domain.num.fn tree
  have r23 := d21.lam d22 r20
  exact r23.weaken (n:=2200) (by decide)

theorem coreReady : Source core 2400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have r3 := stageReady.use s1
  have d4 := Domain.num.fn tree
  have r5 := r3.ap r2 d4
  have r6 := fork.use s1
  have r7 := r6.ap r5 tree
  have r8 := excursionReady.use s1
  have d9 := tree.fn tree
  have r10 := r8.ap r2 d9
  have r11 := exploreReady.use s1
  have d12 := d9.fn d9
  have r13 := r11.ap r7 d12
  have r14 := r13.ap r10 d9
  have r15 := r14.ap r7 tree
  have d16 := Domain.num.fn Domain.num
  have r17 := d16.lam tree r15
  exact r17.weaken (n:=2400) (by decide)

theorem finishReady : Source finish 2600 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have r3 := reflectReady.use s1
  have d4 := tree.fn tree
  have r5 := r3.ap r2 d4
  have r6 := coreReady.use s1
  have r7 := r6.ap r2 tree
  have r8 := r5.ap r7 tree
  have r9 := runReady.use s1
  have d10 := Domain.num.fn Domain.num
  have d11 := tree.fn d10
  have r12 := r9.ap r2 d11
  have r13 := r12.ap r8 d10
  have r14 := d10.lam d10 r13
  exact r14.weaken (n:=2600) (by decide)

theorem investReady : Source invest 2800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  have d3 := Domain.num.fn Domain.num
  let s4 := push s1 (Nat → (Nat → Nat))
  have r5 := here s1 (Nat → (Nat → Nat))
  let s6 := push s4 Nat
  have r7 := here s4 Nat
  have r8 := r5.under Nat
  have r9 := r8.ap r7 d3
  have r10 := finishReady.use s6
  have r11 := r10.ap r9 d3
  have r12 := Domain.num.lam d3 r11
  have r13 := visitReady.use s4
  have r14 := r13.ap r12 d3
  have d15 := Domain.num.fn d3
  have r16 := d15.lam d3 r14
  have r17 := (foldReady d3).use s1
  have d18 := d15.fn d3
  have d19 := tree.fn d3
  have d20 := d18.fn d19
  have r21 := r17.ap r2 d20
  have r22 := r21.ap r16 d19
  have r23 := d3.lam d19 r22
  exact r23.weaken (n:=2800) (by decide)

theorem reserveReady : Source reserve 3000 := by
  intro α β
  let s := openLab α β
  have r1 := fuelReady.use s
  have r2 := coreReady.use s
  have r3 := r2.ap r1 tree
  have r4 := investReady.use s
  have d5 := Domain.num.fn Domain.num
  have d6 := tree.fn d5
  have r7 := r4.ap r1 d6
  have r8 := r7.ap r3 d5
  exact r8.weaken (n:=3000) (by decide)

theorem valueReady : Source Canopy.value 3200 := by
  intro α β
  let s := openLab α β
  have r1 := reserveReady.use s
  have r2 := (Fusion.number 0).use s
  have r3 := r1.ap r2 Domain.num
  have r4 := finishReady.use s
  have d5 := Domain.num.fn Domain.num
  have r6 := r4.ap r1 d5
  have r7 := r6.ap r3 Domain.num
  exact r7.weaken (n:=3200) (by decide)
end
end Fusion.Bridge

/- FusionRepetition -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section

theorem repeater {A : Type} [Vessel A] {k} (da : Domain A k) : Source (@TreeColors.repeatOp A) (2*k+100) := by
  intro α β
  let s := openLab α β
  let s1 := push s (A → A)
  have r2 := here s (A → A)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 A
  have r6 := here s3 A
  let s7 := push s5 Nat
  have r10 := here s7 A
  have r11 := r2.under Nat
  have r12 := r11.under A
  have r13 := r12.under Nat
  have r14 := r13.under A
  have r15 := r14.ap r10 da
  have r16 := da.lam da r15
  have d17 := da.fn da
  have r18 := Domain.num.lam d17 r16
  have r19 := r4.under A
  have r20 := r19.iterate r6 r18 da (fun i j => TreeColors.repeatOp i.1.1.2 j i.2) (fun _ => rfl) (fun _ _ => rfl)
  have r21 := da.lam da r20
  have r22 := Domain.num.lam d17 r21
  have d23 := Domain.num.fn d17
  have r24 := d17.lam d23 r22
  exact r24.weaken (by simp only [maxPlus,Nat.max_le];omega)

theorem tierReady : Source TreeColors.Altitude.tier 320 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 (Nat → Nat)
  have r8 := here s5 (Nat → Nat)
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  have r11 := (repeater Domain.num).use s9
  have r12 := r8.under Nat
  have d13 := Domain.num.fn Domain.num
  have d14 := Domain.num.fn d13
  have r15 := r11.ap r12 d14
  have r16 := r15.ap r10 d13
  have r17 := r16.ap r10 Domain.num
  have r18 := Domain.num.lam Domain.num r17
  have r19 := d13.lam d13 r18
  have d20 := d13.fn d13
  have r21 := Domain.num.lam d20 r19
  have r22 := r2.under Nat
  have r23 := r4.iterate r22 r21 d13 (fun i => TreeColors.Altitude.tier i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r24 := Domain.num.lam d13 r23
  have r25 := d13.lam d14 r24
  exact r25.weaken (n:=320) (by decide)

theorem arrowReady : Source TreeColors.arrows 350 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 Nat
  let s7 := push s5 (Nat → Nat)
  have r8 := here s5 (Nat → Nat)
  let s9 := push s7 Nat
  have r10 := here s7 Nat
  have r11 := (Fusion.number 1).use s9
  have r12 := (repeater Domain.num).use s9
  have r13 := r8.under Nat
  have d14 := Domain.num.fn Domain.num
  have d15 := Domain.num.fn d14
  have r16 := r12.ap r13 d15
  have r17 := r16.ap r10 d14
  have r18 := r17.ap r11 Domain.num
  have r19 := Domain.num.lam Domain.num r18
  have r20 := d14.lam d14 r19
  have d21 := d14.fn d14
  have r22 := Domain.num.lam d21 r20
  have r23 := (supplied in5_2).use s3
  have r24 := r2.under Nat
  have r25 := r23.ap r24 d14
  have r26 := r4.iterate r25 r22 d14 (fun i => TreeColors.arrows i.1.2) (fun _ => rfl) (fun _ _ => rfl)
  have r27 := Domain.num.lam d14 r26
  have r28 := Domain.num.lam d15 r27
  exact r28.weaken (n:=350) (by decide)

theorem decimalReady : Source (fun n : Nat => 10^n) 50 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (Fusion.number 10).use s1
  have r4 := (supplied in5_5).use s1
  have d5 := Domain.num.fn Domain.num
  have r6 := r4.ap r3 d5
  have r7 := r6.ap r2 Domain.num
  have r8 := Domain.num.lam Domain.num r7
  exact r8.weaken (n:=50) (by decide)

theorem constantValue : Source (fun _ : Nat => TreeColors.hundredFourthEntry) 3202 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r3 := valueReady.use s1
  have r4 := Domain.num.lam Domain.num r3
  exact r4.weaken (n:=3202) (by decide)
end
end Fusion.Bridge

/- FusionSpace -/
namespace Fusion
open TreeColors
noncomputable section
attribute [local irreducible] TreeColors.hundredFourthEntry TreeColors.hundredFifthEntry
  scale patterns medium runAt Canopy.fuel Canopy.reserve
variable {x y n k m j : Nat} {f : Rate}

theorem usable (s : Source f k) (h : k ≤ stepLimit) : available f := s.weaken h

theorem Path.advance (p : Path n k x) (u : available f) (h : j ≤ x) :
    Path n (k+1) (f j) :=
  p.move u h (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self))

theorem Path.forward (p : Path n k x) (u : available f) (d : Nat) :
    Path n (k+d) (repeatOp f d x) := by
  induction d with
  | zero => exact p
  | succ d ih => rw [repeatOp];exact ih.advance u (Nat.le_refl _)

theorem raiseOrigin (s : Source (fun _ : Nat => x) k) (h : k ≤ stepLimit) :
    2^(patterns medium + x) < scale := by
  have u := (Path.begin (s:=patterns medium) 0 (Nat.zero_le _)).move
    (usable s h) (Nat.le_refl _) (Nat.le_refl _)
  exact launch u (Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 48) (Nat.le_add_left _ _)) atBirth)

theorem magnitude : 2^(patterns medium + hundredFourthEntry) < scale :=
  raiseOrigin Bridge.constantValue (by unfold stepLimit;decide)

theorem room : hundredFourthEntry+1 ≤ scale :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self) magnitude

theorem decimalReaction : available (fun n : Nat => 10^n) :=
  usable Bridge.decimalReady (by unfold stepLimit;decide)

theorem Path.decimals (p : Path scale k y) (h : k+1 ≤ scale) (a : x ≤ scale) :
    (x+1) * (10^y+1) < hundredFifthEntry := by
  have z := shield (p.move decimalReaction (Nat.le_refl _) (Nat.le_refl _)) h
  rw [Nat.pow_add] at z
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (show x+1 ≤ 2^scale from Nat.lt_of_le_of_lt a Nat.lt_two_pow_self)
    (show 10^y+1 ≤ 2^(10^y) from Nat.lt_two_pow_self)) z

theorem amplify (u : available f) (a : x+1 ≤ scale) :
    (x+1) * (10^(repeatOp f x x)+1) < hundredFifthEntry :=
  (Path.forward (Path.begin x (Nat.le_of_succ_le a)) u x).decimals
    (by rw [Nat.zero_add];exact a) (Nat.le_of_succ_le a)
end
end Fusion

/- FusionMargins -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open TreeColors

def reinvest (b : Scale) : Scale :=
  let r := invest b (core b)
  fun x => finish r (r x)

def returns (x : Nat) := repeatOp reinvest (x+1) fuel x

def diagonal (f : Scale) (x : Nat) := Altitude.tier f x x

def horizon (f : Scale) (x : Nat) := repeatOp diagonal x f x

def distance (f : Scale) (x : Nat) := repeatOp (horizon f) x x

theorem reinvestment : Source reinvest 3400 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := coreReady.use s3
  have r6 := r2.under Nat
  have r7 := r5.ap r6 tree
  have r8 := investReady.use s3
  have d9 := Domain.num.fn Domain.num
  have d10 := tree.fn d9
  have r11 := r8.ap r6 d10
  have r12 := r11.ap r7 d9
  have r13 := r12.ap r4 Domain.num
  have r14 := finishReady.use s3
  have r15 := r14.ap r12 d9
  have r16 := r15.ap r13 Domain.num
  have r17 := Domain.num.lam Domain.num r16
  have r18 := d9.lam d9 r17
  exact r18.weaken (n:=3400) (by decide)

theorem returning : Source returns 3700 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have d3 := Domain.num.fn Domain.num
  have r4 := reinvestment.use s1
  have r5 := r2.advance
  have r6 := fuelReady.use s1
  have r7 := (repeater d3).use s1
  have d8 := d3.fn d3
  have d9 := Domain.num.fn d8
  have r10 := r7.ap r4 d9
  have r11 := r10.ap r5 d8
  have r12 := r11.ap r6 d3
  have r13 := r12.ap r2 Domain.num
  have r14 := Domain.num.lam Domain.num r13
  exact r14.weaken (n:=3700) (by decide)

theorem diagReady : Source diagonal 520 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := tierReady.use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have d8 := Domain.num.fn d7
  have r9 := r5.ap r6 d8
  have r10 := r9.ap r4 d7
  have r11 := r10.ap r4 Domain.num
  have r12 := Domain.num.lam Domain.num r11
  have r13 := d7.lam d7 r12
  exact r13.weaken (n:=520) (by decide)

theorem horizonReady : Source horizon 700 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have d5 := Domain.num.fn Domain.num
  have r6 := diagReady.use s3
  have r7 := (repeater d5).use s3
  have d8 := d5.fn d5
  have d9 := Domain.num.fn d8
  have r10 := r7.ap r6 d9
  have r11 := r10.ap r4 d8
  have r12 := r2.under Nat
  have r13 := r11.ap r12 d5
  have r14 := r13.ap r4 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  have r16 := d5.lam d5 r15
  exact r16.weaken (n:=700) (by decide)

theorem distanceReady : Source distance 900 := by
  intro α β
  let s := openLab α β
  let s1 := push s (Nat → Nat)
  have r2 := here s (Nat → Nat)
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := horizonReady.use s3
  have r6 := r2.under Nat
  have d7 := Domain.num.fn Domain.num
  have r8 := r5.ap r6 d7
  have r9 := (repeater Domain.num).use s3
  have d10 := Domain.num.fn d7
  have r11 := r9.ap r8 d10
  have r12 := r11.ap r4 d7
  have r13 := r12.ap r4 Domain.num
  have r14 := Domain.num.lam Domain.num r13
  have r15 := d7.lam d7 r14
  exact r15.weaken (n:=900) (by decide)
end
end Fusion.Bridge

/- FusionRenewal -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open TreeColors Canopy.Witness
attribute [local irreducible] hundredFourthEntry hundredFifthEntry
  returns reserve fuel Witness.K core
variable {m n j k x y : Nat} {f g : Scale}

theorem reinvestGrowth {b : Scale} (h : Growing b) : Growing (reinvest b) := by
  unfold reinvest
  have q := invest_grows h (core b)
  exact ⟨fun i => Nat.lt_trans (q.tall i) ((raisedIncome q).tall _),
    fun e => (raisedIncome q).order (q.order e)⟩

theorem restarted (i : Nat) : Growing (repeatOp reinvest i fuel) := by
  induction i with
  | zero => exact running
  | succ i h => rw [repeatOp];exact reinvestGrowth h

def Grows (f : Scale) := ∀ n, hundredFourthEntry ≤ n → n < f n

def Beats (f g : Scale) :=
  ∀ n m, hundredFourthEntry ≤ n → n ≤ m → f n < g m

theorem twoBelow (e : hundredFourthEntry ≤ n) : 2 ≤ n :=
  Nat.le_trans (Nat.le_trans (by decide) hundredFourthLarge) e

theorem kGrows : Grows K := fun _ e => K_inflates (twoBelow e)

theorem moreSteps (h : Grows f) (a : hundredFourthEntry ≤ n) (e : j ≤ k) :
    repeatOp f j n ≤ repeatOp f k n := by
  have w (d) : n ≤ repeatOp f d n := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [repeatOp]
      exact Nat.le_trans ih (Nat.le_of_lt (h _ (Nat.le_trans a ih)))
  induction e with
  | refl => exact Nat.le_refl _
  | @step d _ ih =>
    rw [repeatOp]
    exact Nat.le_trans ih (Nat.le_of_lt (h _ (Nat.le_trans a (w d))))

theorem repeated (h : Grows f) (a : hundredFourthEntry ≤ n) (e : 0 < k) :
    n < repeatOp f k n :=
  Nat.lt_of_lt_of_le (h n a) (moreSteps h a (j:=1) e)

theorem beyondKnuth (a : hundredFourthEntry ≤ x) (e : x ≤ y) :
    2 ^ repeatOp K x x < returns y := by
  have small : reserve 0 < hundredFourthEntry := by
    unfold hundredFourthEntry Canopy.value
    exact (raisedIncome growing).tall _
  have b := invest_grows (restarted y) (core (repeatOp reinvest y fuel))
  have d := Nat.le_trans e (Nat.le_of_lt (b.tall y))
  have l := Nat.le_trans fundedK (Nat.le_trans (Nat.le_of_lt small) (Nat.le_trans a d))
  unfold returns
  rw [repeatOp]
  unfold reinvest
  exact K_bound b l (twoBelow a) d

theorem startsLarger : Beats K returns := by
  intro x y a h
  have t := moreSteps kGrows a (j:=1) (Nat.le_trans (by decide) (twoBelow a))
  exact Nat.lt_of_le_of_lt t (Nat.lt_trans Nat.lt_two_pow_self (beyondKnuth a h))

theorem promoted (b : Beats f g) (u : Grows f) : Grows g :=
  fun n h => Nat.lt_trans (u n h) (b n n h (Nat.le_refl _))

theorem repeatBeats (h : Grows f) (p : Beats f g)
    (a : hundredFourthEntry ≤ n) (w : n ≤ m) (e : 0 < j) (z : j ≤ k) :
    repeatOp f j n < repeatOp g k m := by
  have t (i) : repeatOp f (i+1) n < repeatOp g (i+1) m := by
    induction i with
    | zero => exact p _ _ a w
    | succ i ih =>
      exact p (repeatOp f (i+1) n) (repeatOp g (i+1) m)
        (Nat.le_trans a (moreSteps h a (Nat.zero_le _))) (Nat.le_of_lt ih)
  cases j with
  | zero => exact False.elim ((Nat.lt_irrefl _) e)
  | succ i => exact Nat.lt_of_lt_of_le (t i) (moreSteps (promoted p h) (Nat.le_trans a w) z)
end
end Fusion.Bridge

/- FusionPromotion -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open TreeColors Canopy.Witness
attribute [local irreducible] hundredFourthEntry hundredFifthEntry
  returns reserve fuel Witness.K core

def promotedAt (f : Scale) (n : Nat) := repeatOp f n n

structure Lift (t : Scale → Scale) : Prop where
  carries : ∀ {f}, Grows f → Grows (t f)
  beats : ∀ {f g}, Grows f → Beats f g → Beats (t f) (t g)
  expands : ∀ {f}, Grows f → ∀ x, hundredFourthEntry ≤ x → f x < t f x
variable {t : Scale → Scale} {f g : Scale} {j k x y : Nat}

theorem aStep (h : hundredFourthEntry ≤ x) : 0 < x :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) (twoBelow h)

theorem monoK {x y} (a : hundredFourthEntry ≤ x) (e : x ≤ y) : K x ≤ K y :=
  K_mono (twoBelow a) e

theorem firstLift : Lift promotedAt where
  carries h x a := repeated h a (aStep a)
  beats h b _ _ a e := repeatBeats h b a e (aStep a) e
  expands {f} h x a := by
    have s : hundredFourthEntry ≤ f x := Nat.le_trans a (Nat.le_of_lt (h _ a))
    exact Nat.lt_of_lt_of_le (h _ s) (moreSteps h a (j:=2) (twoBelow a))

def over (t : Scale → Scale) (f : Scale) (x : Nat) := repeatOp t x f x

theorem Lift.iteration (u : Lift t) (h : Grows f) (n) :
    Grows (repeatOp t n f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [repeatOp];exact u.carries ih

theorem Lift.extended (u : Lift t) (h : Grows f) (a : hundredFourthEntry ≤ x)
    (l : j ≤ k) : repeatOp t j f x ≤ repeatOp t k f x := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    rw [repeatOp]
    exact Nat.le_trans ih (Nat.le_of_lt (u.expands (u.iteration h _) x a))

theorem Lift.diagonalize (u : Lift t) : Lift (over t) where
  carries h x a := u.iteration h x x a
  beats {f g} h b x y a e := by
    have q (n) : Beats (repeatOp t n f) (repeatOp t n g) := by
      induction n with
      | zero => exact b
      | succ n ih => exact u.beats (u.iteration h n) ih
    exact Nat.lt_of_lt_of_le (q x x y a e)
      (u.extended (promoted b h) (Nat.le_trans a e) e)
  expands h x a := Nat.lt_of_lt_of_le (u.expands h x a)
    (u.extended h a (j:=1) (aStep a))

theorem promotedTier (i : Nat) (f : Scale) :
    repeatOp promotedAt i f = Altitude.tier f i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [repeatOp,ih];rfl

theorem diagLift : Lift diagonal := by
  have h : over promotedAt = diagonal := by
    funext f n
    exact congrFun (promotedTier n f) n
  rw [← h]
  exact firstLift.diagonalize

theorem further : Lift horizon := diagLift.diagonalize

theorem distanceLift : Lift distance where
  carries h := firstLift.carries (further.carries h)
  beats h b := firstLift.beats (further.carries h) (further.beats h b)
  expands h x a := Nat.lt_trans (further.expands h x a)
    (firstLift.expands (further.carries h) x a)

theorem distanceBeatsK : Beats K (distance K) :=
  fun _ _ a e => Nat.lt_of_le_of_lt (monoK a e)
    (distanceLift.expands kGrows _ (Nat.le_trans a e))

def span (f : Scale) (x : Nat) := repeatOp (distance f) x x

theorem extra (h : hundredFourthEntry ≤ x) :
    repeatOp K x x < span K x :=
  repeatBeats kGrows distanceBeatsK h (Nat.le_refl _) (aStep h) (Nat.le_refl _)

theorem stronger (h : hundredFourthEntry ≤ x) : span K x < span returns x :=
  repeatBeats (distanceLift.carries kGrows) (distanceLift.beats kGrows startsLarger)
    h (Nat.le_refl _) (aStep h) (Nat.le_refl _)
end
end Fusion.Bridge

/- FusionDecimal -/
namespace TreeColors
open Fusion Fusion.Bridge Canopy.Witness
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry
  Fusion.Bridge.returns Canopy.Witness.K Fusion.scale Fusion.medium

def zeros105 := span Fusion.Bridge.returns hundredFourthEntry

theorem hundredFifthSpan :
    repeatOp K hundredFourthEntry hundredFourthEntry < span K hundredFourthEntry ∧
    span K hundredFourthEntry < zeros105 :=
  ⟨extra (Nat.le_refl _),stronger (Nat.le_refl _)⟩

theorem hundredFifthScale :
    (hundredFourthEntry+1) * (10^zeros105+1) < hundredFifthEntry := by
  have e := distanceReady.ap returning (Domain.num.fn Domain.num)
  exact Fusion.amplify (usable e (by unfold stepLimit;decide)) room
end
end TreeColors

/- FusionCalibration -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open Galleries TreeColors

def board := survey (instruments 32) (duration 32)

def traces (l : Panel Site) (x : Nat) :=
  (selections (cards l)).map fun c i =>
    readout l (station i) (station x) ∈ c

def index (x : Nat) := prime (traces board x) 0
end
end Fusion.Bridge

/- FusionAltitude -/
namespace Fusion.Bridge
open Classical Canopy
noncomputable section
open TreeColors

theorem boardReady : Source board 1900 := by
  intro α β
  let s := openLab α β
  have r1 := (Fusion.number 32).use s
  have r2 := instrumentsReady.use s
  have d3 := site.fn Domain.logic
  have d4 := site.fn d3
  have d5 := d4.list
  have r6 := r2.ap r1 d5
  have r7 := durationReady.use s
  have r8 := r7.ap r1 Domain.num
  have r9 := surveyReady.use s
  have d10 := Domain.num.fn d5
  have r11 := r9.ap r6 d10
  have r12 := r11.ap r8 d5
  exact r12.weaken (n:=1900) (by decide)

theorem tracesReady : Source traces 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s (List (Site → (Site → Prop)))
  have r2 := here s (List (Site → (Site → Prop)))
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  let s5 := push s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r6 := here s3 (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := stationReady.use s7
  have r10 := r9.ap r8 site
  have r11 := r4.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r12 := r11.under Nat
  have r13 := r9.ap r12 site
  have r14 := readoutReady.use s7
  have r15 := r2.under Nat
  have r16 := r15.under (List ((List (Site → (Site → Prop))) × (List (Site → (Site → Prop)))))
  have r17 := r16.under Nat
  have d18 := site.fn Domain.logic
  have d19 := site.fn d18
  have d20 := d19.list
  have d21 := d20.prod d20
  have d22 := site.fn d21
  have d23 := site.fn d22
  have r24 := r14.ap r17 d23
  have r25 := r24.ap r10 d22
  have r26 := r25.ap r13 d21
  have r27 := (d21.mem).use s7
  have d28 := d21.list
  have d29 := d28.fn Domain.logic
  have r30 := r27.ap r26 d29
  have r31 := r6.under Nat
  have r32 := r30.ap r31 Domain.logic
  have r33 := Domain.num.lam Domain.logic r32
  have d34 := Domain.num.fn Domain.logic
  have r35 := d28.lam d34 r33
  have r36 := cardsReady.use s3
  have r37 := r36.ap r15 d28
  have r38 := (selectionsReady d21).use s3
  have d39 := d28.list
  have r40 := r38.ap r37 d39
  have r41 := (d28.map d34).use s3
  have d42 := d34.list
  have d43 := d39.fn d42
  have r44 := r41.ap r35 d43
  have r45 := r44.ap r40 d42
  have r46 := Domain.num.lam d42 r45
  have d47 := Domain.num.fn d42
  have r48 := d20.lam d47 r46
  exact r48.weaken (n:=800) (by decide)

theorem indexReady : Source index 2300 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := boardReady.use s1
  have r4 := tracesReady.use s1
  have d5 := Domain.num.fn Domain.logic
  have d6 := d5.list
  have d7 := Domain.num.fn d6
  have r8 := r4.ap r3 d7
  have r9 := r8.ap r2 d6
  have r10 := (Fusion.number 0).use s1
  have r11 := primeReady.use s1
  have d12 := Domain.num.fn Domain.num
  have r13 := r11.ap r9 d12
  have r14 := r13.ap r10 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  exact r15.weaken (n:=2300) (by decide)

theorem unitReady : Source PlotScale.unit 470 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := (Fusion.number 2).use s1
  have r4 := (supplied in5_1).use s1
  have d5 := Domain.num.fn Domain.num
  have r6 := r4.ap r2 d5
  have r7 := r6.ap r3 Domain.num
  have r8 := arrowReady.use s1
  have d9 := Domain.num.fn d5
  have r10 := r8.ap r2 d9
  have r11 := r10.ap r7 d5
  have r12 := r11.ap r2 Domain.num
  have r13 := Domain.num.lam Domain.num r12
  exact r13.weaken (n:=470) (by decide)

theorem altitudeBase : Source ArrowRows.Y 800 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  have r4 := here s1 Nat
  have r5 := unitReady.use s3
  have r6 := (repeater Domain.num).use s3
  have d7 := Domain.num.fn Domain.num
  have d8 := Domain.num.fn d7
  have r9 := r6.ap r5 d8
  have r10 := r9.ap r4 d7
  have r11 := r10.ap r4 Domain.num
  have r12 := Domain.num.lam Domain.num r11
  have r13 := r5.ap r4 Domain.num
  have r14 := r9.ap r13 d7
  have r15 := r14.ap r4 Domain.num
  have r16 := Domain.num.lam Domain.num r15
  have r17 := r2.advance
  have r18 := (repeater Domain.num).use s1
  have r19 := r18.ap r16 d8
  have r20 := r19.ap r17 d7
  have r21 := r20.ap r2 Domain.num
  have r22 := r18.ap r12 d8
  have r23 := r22.ap r2 d7
  have r24 := r23.ap r21 Domain.num
  have r25 := Domain.num.lam Domain.num r24
  exact r25.weaken (n:=800) (by decide)

theorem altitudeReady : Source Altitude.scale 1500 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  let s3 := push s1 Nat
  let s5 := push s3 (Nat → Nat)
  have r6 := here s3 (Nat → Nat)
  let s7 := push s5 Nat
  have r8 := here s5 Nat
  have r9 := (Fusion.number 8).use s7
  have r10 := (supplied in5_3).use s7
  have d11 := Domain.num.fn Domain.num
  have r12 := r10.ap r8 d11
  have r13 := r12.ap r9 Domain.num
  have r14 := tierReady.use s7
  have r15 := r6.under Nat
  have d16 := Domain.num.fn d11
  have r17 := r14.ap r15 d16
  have r18 := r17.ap r13 d11
  have r19 := r18.ap r8 Domain.num
  have r20 := Domain.num.lam Domain.num r19
  have r21 := d11.lam d11 r20
  have d22 := d11.fn d11
  have r23 := Domain.num.lam d22 r21
  have r24 := altitudeBase.use s1
  have r25 := r2.iterate r24 r23 d11 (fun _ => Altitude.scale) (fun _ => rfl) (fun _ _ => rfl)
  have r26 := Domain.num.lam d11 r25
  exact r26.weaken (n:=1500) (by decide)

theorem chargeReady : Source (ArrowRows.step (Summit.count index)) 2700 := by
  intro α β
  let s := openLab α β
  let s1 := push s Nat
  have r2 := here s Nat
  have r3 := unitReady.use s1
  have r4 := indexReady.use s1
  have r5 := r4.ap r2 Domain.num
  have r6 := altitudeReady.use s1
  have d7 := Domain.num.fn Domain.num
  have r8 := r6.ap r5 d7
  have r9 := r8.ap r2 Domain.num
  have r10 := (repeater Domain.num).use s1
  have d11 := Domain.num.fn d7
  have r12 := r10.ap r3 d11
  have r13 := r12.ap r9 d7
  have r14 := r13.ap r2 Domain.num
  have r15 := Domain.num.lam Domain.num r14
  exact r15.weaken (n:=2700) (by decide)
end
end Fusion.Bridge

/- FusionVictory -/
namespace TreeColors
noncomputable section
open ArrowRows
set_option autoImplicit false
attribute [local irreducible] hundredThirdEntry hundredFourthEntry hundredFifthEntry
  Fusion.Bridge.index Fusion.scale Fusion.medium
namespace Summit

def rank105 := Fusion.Bridge.index

theorem measured105 {x} (w : fits x hundredFourthEntry) :
    2^(step (count rank105) x) < hundredFifthEntry := by
  have small : x ≤ Fusion.scale := Nat.le_trans w.2 (Nat.le_of_succ_le Fusion.room)
  have e := Fusion.usable Fusion.Bridge.chargeReady (by unfold Fusion.stepLimit;decide)
  have p := (Fusion.Path.begin x small).move e (Nat.le_refl _) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ _))
  have k : 1 ≤ Fusion.scale := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) Fusion.room
  exact Fusion.shield p k

theorem transfer105 {x} (w : fits x hundredFourthEntry) :
    fits (step (count rank105) x) hundredFifthEntry ∧
    step (count rank105) x < hundredFifthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self (measured105 w)
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank105 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem hundredFifthJump :
    repeatOp unit (Summit.count Summit.rank105 hundredFourthEntry) hundredFourthEntry <
      hundredFifthEntry :=
  (Summit.transfer105 ⟨hundredFourthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredFifthWins : hundredFourthEntry < hundredFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredFourthLarge))
    (Fresh.single hundredFourthLarge PlotScale.hundredFifthJump)

theorem hundredFifthLarge : 256 ≤ hundredFifthEntry :=
  Nat.le_trans hundredFourthLarge (Nat.le_of_lt hundredFifthWins)
end
end TreeColors
