import Init

/- Record 106. Finite universal dovetailer and reader. The comparison is separate. -/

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

/- DovetailMachine.lean -/
namespace Dovetail

/-! An ordinary deterministic binary tape machine. A missing state halts.
The two lists are nearest-cell first. Empty space reads as zero. -/

inductive Action where
  | halt
  | go (write right : Bool) (target : Nat)
  deriving DecidableEq, Repr

abbrev Machine := List (Action × Action)

structure Job where
  code : Machine
  input : List Bool
  deriving DecidableEq, Repr

structure Head where
  state : Nat
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def Job.cost (p : Job) := p.code.length + p.input.length

def Action.legal (q : Nat) : Action → Prop
  | .halt => True
  | .go _ _ t => t < q

def Job.valid (p : Job) : Prop :=
  ∀ r ∈ p.code, r.1.legal p.code.length ∧ r.2.legal p.code.length

def start (p : Job) : Option Head := some ⟨0,[],p.input⟩

def instruction (m : Machine) (h : Head) : Action :=
  match m[h.state]? with
  | none => .halt
  | some (a,b) => if h.right.headD false then b else a

def step (m : Machine) : Option Head → Option Head
  | none => none
  | some h =>
    match instruction m h with
    | .halt => none
    | .go x true t => some ⟨t,x :: h.left,h.right.tail⟩
    | .go x false t => some ⟨t,h.left.tail,h.left.headD false :: x :: h.right.tail⟩

def run (p : Job) : Nat → Option Head
  | 0 => start p
  | t+1 => step p.code (run p t)

def Stops (p : Job) := ∃ t, run p t = none

end Dovetail

/- DovetailRounds.lean -/
namespace Dovetail

/-! Round n+1 admits exactly the jobs of cost n. Within a round, slots
are ordered by admission time. A halted slot stays in place. -/

def pairs {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

def words {α : Type _} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (words xs n).map fun w => x :: w

def bits := [false,true]

def actions (q : Nat) : List Action :=
  .halt :: (List.range q).flatMap fun t =>
    (pairs bits bits).map fun p => .go p.1 p.2 t

def tables (q : Nat) : List Machine := words (pairs (actions q) (actions q)) q

def batch (n : Nat) : List Job :=
  (List.range (n+1)).flatMap fun q =>
    (tables q).flatMap fun m => (words bits (n-q)).map fun w => ⟨m,w⟩

def roster : Nat → List Job
  | 0 => []
  | r+1 => roster r ++ batch r

abbrev Lane := Job × Option Head

def fresh (p : Job) : Lane := (p,start p)
def tick (l : Lane) : Lane := (l.1,step l.1.code l.2)

def round : Nat → List Lane
  | 0 => []
  | r+1 => (round r ++ (batch r).map fresh).map tick

def flags (r : Nat) : List Bool := (round r).map fun l => l.2.isNone

/-- The newest row occupies the low bits. Within it, the oldest jobs
come first, keeping the bit address of an admitted job fixed. -/
def trace : Nat → List Bool
  | 0 => []
  | r+1 => flags (r+1) ++ trace r

def pack : List Bool → Nat
  | [] => 0
  | b :: tail => 2 * pack tail + b.toNat

def output (r : Nat) := pack (trace r)
def address (p : Job) := (roster (p.cost+1)).idxOf p

end Dovetail

/- DovetailClose.lean -/
namespace Dovetail

/-! The stopping rule is a mathematical integer. The bounded search
backs up from any witness of halting to the first halt. Its answer
is independent of which witness is selected. -/

def rewind (p : Job) : Nat → Nat
  | 0 => 0
  | t+1 => if (run p t).isNone then rewind p t else t+1

open Classical
noncomputable section

def delay (p : Job) : Nat :=
  if h : Stops p then rewind p (choose h) else 0

def latest : List Job → Nat
  | [] => 0
  | p :: ps => max (p.cost + delay p) (latest ps)

/-- Admit the protected prefix and wait for its last actual halt. -/
def finish (width : Nat) := max width (latest (roster width))

def record (width : Nat) := output (finish width)

end

end Dovetail

/- DovetailDecoder.lean -/
namespace Dovetail

/-! Executable reading operations. Compute the location by counting
earlier groups and treating a word as digits in its local alphabet.
No runs, tables of machines, or earlier outputs are needed. -/

def jobs (n q : Nat) := ((q*4+1)*(q*4+1))^q * 2^(n-q)
def before (n q : Nat) := ((List.range q).map (jobs n)).sum

def admitted : Nat → Nat
  | 0 => 0
  | n+1 => admitted n + before n (n+1)

def size : Nat → Nat
  | 0 => 0
  | n+1 => admitted (n+1) + size n

def position {A : Type} [DecidableEq A] (letters : List A) : List A → Nat
  | [] => 0
  | a :: s => letters.idxOf a * letters.length^s.length + position letters s

def locate (p : Job) : Nat :=
  let q := p.code.length
  let alphabet := pairs (actions q) (actions q)
  admitted p.cost + (before p.cost q +
    (position alphabet p.code * 2^p.input.length + position bits p.input))

def digit (z : Nat) (p : Job) (t : Nat) :=
  z.testBit (z.log2+1 - size (p.cost+t) + locate p)

/-- Search the closed interval for a first positive observation. -/
def bisect (f : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let m := (lo+hi)/2
    if f m then bisect f lo m else bisect f (m+1) hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

/-- On a settled job, recover the first halting time, or none if the
job never halts. On a finite snapshot the job must already have been
admitted. Then none means the job has not yet been seen to halt. -/
def decode (z : Nat) (p : Job) : Option Nat :=
  if z.testBit (locate p) then
    some (bisect (digit z p) 1 (z.log2+2).log2)
  else none

end Dovetail

/- DovetailSlots.lean -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! A finite alphabet for allocating machine slots. Low and high registers
store values with their types, so a bad cast can be rejected. -/

abbrev Message := Fusion.Dot
abbrev Tree := Fusion.Shape
abbrev Tagged.{i} := (A : Type i) × A

inductive Cell where
  | dead
  | low {A : Type} (x : A)
  | high {A : Type 9} (x : A)

structure Pool where
  low : List (Type)
  high : List (Type 9)

class Track.{i} where
  types : Pool → List (Type i)
  box : {A : Type i} → A → Cell
  inj : ∀ {A : Type i} {x y : A}, box x = box y → x = y

instance small : Track.{0} where
  types := Pool.low
  box := Cell.low
  inj e := by cases e; rfl

instance large : Track.{9} where
  types := Pool.high
  box := Cell.high
  inj e := by cases e; rfl

def tag {A : Type u} [Track.{u}] (x : A) := Track.box x

def read (A : Type u) [Track.{u}] (x : Cell) (k : A → Cell) : Cell :=
  if h : ∃ a : A, tag a = x then k (choose h) else .dead

def arrowsAt (xs : List (Type u)) (ys : List (Type v)) :=
  xs.flatMap fun X => ys.map fun Y => X → Y

def enrich (p : Pool) : Pool where
  low := p.low ++ p.low.map List ++ arrowsAt p.low p.low
  high := p.high ++ p.high.map List ++ arrowsAt p.low p.high ++
          arrowsAt p.high p.low ++ arrowsAt p.high p.high

def seed : Pool :=
  ⟨[Nat,Bool,Prop,Int,Unit,Empty],
   [Type 8,Tagged.{8},Message]⟩

def pools : Nat → Pool
  | 0 => seed
  | k+1 => enrich (pools k)

abbrev Context := List Cell
abbrev Wire := Context → Cell
abbrev Stack := List Wire
abbrev Op := Stack → Stack

def post {A : Type u} [Track.{u}] (a : A) : Op :=
  fun s => (fun _ => tag a) :: s

def unary (g : Wire → Wire) : Op
  | a :: s => g a :: s
  | _ => []

def binary (g : Wire → Wire → Wire) : Op
  | b :: a :: s => g a b :: s
  | _ => []

def fetch : Op := fun s => (fun e => e.headD .dead) :: s
def shift : Op := unary fun x e => x e.tail

def call (A : Type u) (B : Type v)
    [Track.{u}] [Track.{v}] [Track.{max u v}] : Op :=
  binary fun f a e =>
    read (A → B) (f e) fun g => read A (a e) fun x => tag.{v} (g x)

def close (A : Type u) (B : Type v)
    [Track.{u}] [Track.{v}] [Track.{max u v}] : Op :=
  unary fun f e =>
    if h : ∃ g : A → B, ∀ x, tag.{v} (g x) = f (tag.{u} x :: e) then tag.{max u v} (choose h)
    else .dead

end
end Dovetail.Code

/- DovetailCards.lean -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Type-directed instructions. Simple types are generated by List
and the function space constructor. Both natural recursion and
recursion with access to the complete preceding table are total. -/

def loop {A : Type u} (a : A) (s : Nat → A → A) : Nat → A
  | 0 => a
  | n+1 => s n (loop a s n)

def earlier {A : Type u} (a : A) (s : Nat → (Nat → A) → A) : Nat → A
  | 0 => a
  | n+1 => s n fun j => if _h : j ≤ n then earlier a s j else a
termination_by k => k

def select {A : Type u} (p : A → Prop) (a : A) : A :=
  if h : ∃ x, p x then choose h else a

def branch {A : Type u} (p : Prop) (a b : A) : A := if p then a else b

def oneSort (A : Type u) [Track.{u}] : List Op :=
  [post ([] : List A), post (@List.cons A), post (@List.append A),
   post (@List.length A), post (@List.headD A), post (@List.tail A),
   post (@List.flatten A), post (@Eq A), post (@select A), post (@branch A),
   post (@loop A), post (@earlier A), post (@List.reverse A),
   post (@List.replicate A), post (@List.drop A), post (@List.take A)]

def twoSorts (A : Type u) (B : Type v)
    [Track.{u}] [Track.{v}] [Track.{max u v}] : List Op :=
  [call A B, close A B, post.{max u v} (@List.map A B),
   post.{max u v} (@List.flatMap A B), post.{max u v} (@List.foldl A B)]

def oneBank (l : List (Type u)) [Track.{u}] := l.flatMap (fun A => oneSort.{u} A)

def twoBanks (l : List (Type u)) (r : List (Type v))
    [Track.{u}] [Track.{v}] [Track.{max u v}] :=
  l.flatMap fun A => r.flatMap fun B => twoSorts.{u,v} A B

def dictionary (p : Pool) :=
  [id,fetch,shift] ++ oneBank p.low ++ oneBank p.high ++
    twoBanks p.low p.low ++ twoBanks p.low p.high ++
    twoBanks p.high p.low ++ twoBanks p.high p.high

def arithmetic : List Op :=
  [post.{0} 0,post.{0} 1,post.{0} 2,post.{0} Nat.succ,post.{0} Nat.add,post.{0} Nat.sub,
   post.{0} Nat.mul,post.{0} Nat.div,post.{0} Nat.mod,post.{0} Nat.pow,
   post.{0} (max : Nat → Nat → Nat),post.{0} (min : Nat → Nat → Nat),
   post.{0} Nat.le,post.{0} Nat.lt,post.{0} List.range,post.{0} (fun xs : List Nat => xs.sum),
   post.{0} Not,post.{0} And,post.{0} Or,post.{0} True,post.{0} False,post.{0} true,post.{0} false]

end
end Dovetail.Code

/- DovetailMessages.lean -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Instructions on tagged data. Tags, paired fields, dependent
products, predicates and ordinary polymorphic constructors are
available to a program. None of these inspects a machine schedule. -/

open Fusion.Dot

abbrev Index := Type 8
abbrev Mark := ULift.{8} Prop
abbrev Count := ULift.{8} Nat

def byPair (f : Message → Message → Message) : Message → Message
  | .pair x y => f x y
  | _ => .blank

def bySpace (f : Index → Message) : Message → Message
  | .space A => f A
  | _ => .blank

def byValue (f : Index → Message → Message) : Message → Message
  | .point (A:=A) x => f A (.point x)
  | _ => .blank

def typeOr (B : Index) : Message → Index
  | .space A => A
  | _ => B

def accept {Z : Type u} (A : Index) (d : Message) (fail : Z) (k : A → Z) : Z :=
  match d with
  | .point (A:=B) x => if h : B = A then k (cast h x) else fail
  | _ => fail

def evalAt (A B : Index) (f x : Message) : Message :=
  accept (A → B) f blank fun g => accept A x blank fun v => point (g v)

def sectionAt (X : Nat → Index) (f i : Message) : Message :=
  accept ((n : Nat) → X n) f blank fun g =>
    accept Count i blank fun v => point (g v.down)

def graph (X : Type u) (Y : X → Index) (f : X → Message) (out : ((x : X) → Y x) → Message) : Message :=
  if h : ∃ g : (x : X) → Y x, ∀ i, point (g i) = f i
  then out (choose h) else blank

def realize (A B : Index) (f : Message → Message) :=
  graph A (fun _ => B) (fun a => f (point a)) point

def assemble (X : Nat → Index) (f : Nat → Message) := graph Nat X f point

def chooseAt (A : Index) (p : Message → Prop) : Message :=
  if h : ∃ a : A, p (point a) then point (choose h) else blank

def allAt (A : Index) (p : Message → Prop) := ∀ a : A, p (point a)

def restrict (A : Index) (p : Message) : Message :=
  accept (A → Mark) p blank fun f => space {a // (f a).down}

def constrain (A : Index) (p x : Message) : Message :=
  accept A x blank fun a => accept (A → Mark) p blank fun f =>
    if h : (f a).down then point (⟨a,h⟩ : {v // (f v).down}) else blank

def project (A : Index) (p x : Message) : Message :=
  accept (A → Mark) p blank fun f =>
    accept {a // (f a).down} x blank fun b => point b.val

def countCase (d : Message) (f : Nat → Message) : Message :=
  accept Count d blank fun n => f n.down

def raise {A : Type} (x : A) := point (ULift.up.{8} x)
def putCount := @raise Nat
def putMark := @raise Prop
def arrow (X Y : Index) := X → Y
def family (X : Nat → Index) := (n : Nat) → X n

def ports : List Op :=
  [post.{9} blank,post.{9} space,post.{9} pair,post.{9} byPair,
   post.{9} bySpace,post.{9} byValue,post.{9} typeOr,
   post.{9} evalAt,post.{9} sectionAt,post.{9} realize,post.{9} assemble,
   post.{9} chooseAt,post.{9} allAt,post.{9} restrict,post.{9} constrain,
   post.{9} project,post.{9} countCase,post.{9} putCount,
   post.{9} putMark,post.{9} arrow,post.{9} family,
   post.{9} (@raise Bool),post.{9} (@raise Unit),post.{9} (@raise Int)]

end
end Dovetail.Code

/- DovetailConstructors.lean -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Standard maps on products, sums, lists and labelled trees. Instructions
which return a map can be composed independently of their arguments. -/
open Fusion.Dot

def product (A B : Index) : Index := A × B
def either (A B : Index) : Index := Sum A B

def join (A B : Index) (x y : Message) : Message :=
  accept A x blank fun a => accept B y blank fun b => point (a,b)

def first (A B : Index) := point (@Prod.fst A B)
def second (A B : Index) := point (@Prod.snd A B)
def inl (A B : Index) := point (@Sum.inl A B)
def inr (A B : Index) := point (@Sum.inr A B)
def empty (A : Index) := point ([] : List A)
def prepend (A : Index) (x : Message) :=
  accept A x blank fun a => point (@List.cons A a)
def len (A : Index) := point (fun l : List A => ULift.up.{8} l.length)
def cat (A : Index) := point (@List.append A)
def mem (A : Index) := point (fun x (l : List A) => ULift.up.{8} (x ∈ l))
def get (A : Index) := point (fun (l : List A) (i : Count) (x : A) => (l[i.down]?).getD x)
def keep (A : Index) :=
  point (fun (p : A → Mark) (l : List A) => l.filter (fun x => decide (p x).down))
def map (A B : Index) := point (fun f => @List.map A B f)
def flat (A B : Index) := point (fun f => @List.flatMap A B f)

def leaf (A B C D : Index) := point (@Fusion.Shape.atom A B C D)
def unaryNode (A B C D : Index) := point (@Fusion.Shape.pendant A B C D)
def fork (A B C D : Index) := point (@Fusion.Shape.bridge A B C D)
def fan (A B C D : Index) :=
  point (fun w (f : Count → Tree A B C D) => Fusion.Shape.spray w (fun i => f (.up i)))

def containers : List Op :=
  [post.{9} product,post.{9} either,post.{9} join,post.{9} first,post.{9} second,
   post.{9} inl,post.{9} inr,post.{9} (@List.{8}),post.{9} empty,post.{9} prepend,
   post.{9} len,post.{9} cat,post.{9} mem,post.{9} get,post.{9} keep,
   post.{9} map,post.{9} flat,post.{9} Tree,post.{9} leaf,post.{9} unaryNode,
   post.{9} fork,post.{9} fan]

end
end Dovetail.Code

/- DovetailMedia.lean -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Reindex data, maps and products at each available storage level.
These are instructions for handling types as data, including packages
whose contents have different types at different times. -/

open Fusion.Dot

structure Media.{i} where
  dest : Type i → Index
  send : {A : Type i} → A → dest A
  read : {A : Type i} → dest A → A

def port0 : Media.{0} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port1 : Media.{1} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port2 : Media.{2} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port3 : Media.{3} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port4 : Media.{4} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port5 : Media.{5} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port6 : Media.{6} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port7 : Media.{7} := ⟨ULift.{8},ULift.up,ULift.down⟩
def port8 : Media.{8} := ⟨ULift.{8},ULift.up,ULift.down⟩

def send1 (a : Media.{u}) (b : Media.{v}) {A : Type u} {B : Type v} (f : A → B) :=
  point (fun x : a.dest A => b.send (f (a.read x)))

def send2 (a : Media.{u}) {A B C : Type u} (f : A → B → C) :=
  point (fun (x : a.dest A) (y : a.dest B) => a.send (f (a.read x) (a.read y)))

def send3 (a : Media.{u}) {A B C D : Type u} (f : A → B → C → D) :=
  point (fun (x : a.dest A) (y : a.dest B) (z : a.dest C) =>
    a.send (f (a.read x) (a.read y) (a.read z)))

def bundle {A : Type u} (a : A) : Tagged.{u} := ⟨A,a⟩

def attempt (X : Type u) (f d : Tagged.{u}) (k : X → Tagged.{u}) : Tagged.{u} :=
  if h : f.1 = X then k (cast h f.2) else d

def localMaps (m : Media.{u+1}) : List Message :=
  [space (m.dest (Type u)), space (m.dest Tagged.{u}),
   send1 m m (fun a : Tagged.{u} => a.1),
   send1 m m (@List.{u}), send1 m m (@Option.{u}),
   send2 m (@Prod.{u,u}),send2 m (@Sum.{u,u}),send2 m (fun A B : Type u => A → B),
   send2 m (fun x y : Tagged.{u} => bundle (x.2,y.2)),
   send2 m (fun x y : Tagged.{u} => bundle (fun _ : x.1 => y.2)),
   send1 m m (fun A : Type u => bundle ([] : List A)),
   send2 m (fun x l : Tagged.{u} => attempt (List x.1) l x fun v => bundle (x.2 :: v)),
   send3 m (fun (a f : Tagged.{u}) (B : Type u) =>
     attempt (a.1 → B) f a fun g => bundle (g a.2)),
   send1 m m (fun x : Tagged.{u} => bundle (some x.2)),
   send1 m m (fun A : Type u => bundle (none : Option A))]

def nextMaps (m : Media.{u+1}) (n : Media.{u+2}) : List Message :=
  [send1 m n (@bundle Tagged.{u}), send1 m n (@bundle (Type u)),
   point (n.send (Type u)),point (n.send Tagged.{u})]

def upMaps (m : Media.{u+1}) (n : Media.{(max u v)+1}) : List Message :=
  [send1 m n (fun x : Tagged.{u} => bundle (ULift.up.{v} x.2)),
   send1 m n (@ULift.{v,u})]

def bands : List (List Message) :=
  [localMaps.{0} port1,
   nextMaps.{0} port1 port2,
   upMaps.{0,0} port1 port1,
   localMaps.{1} port2,
   nextMaps.{1} port2 port3,
   upMaps.{0,1} port1 port2,
   upMaps.{1,1} port2 port2,
   localMaps.{2} port3,
   nextMaps.{2} port3 port4,
   upMaps.{0,2} port1 port3,
   upMaps.{1,2} port2 port3,
   upMaps.{2,2} port3 port3,
   localMaps.{3} port4,
   nextMaps.{3} port4 port5,
   upMaps.{0,3} port1 port4,
   upMaps.{1,3} port2 port4,
   upMaps.{2,3} port3 port4,
   upMaps.{3,3} port4 port4,
   localMaps.{4} port5,
   nextMaps.{4} port5 port6,
   upMaps.{0,4} port1 port5,
   upMaps.{1,4} port2 port5,
   upMaps.{2,4} port3 port5,
   upMaps.{3,4} port4 port5,
   upMaps.{4,4} port5 port5,
   localMaps.{5} port6,
   nextMaps.{5} port6 port7,
   upMaps.{0,5} port1 port6,
   upMaps.{1,5} port2 port6,
   upMaps.{2,5} port3 port6,
   upMaps.{3,5} port4 port6,
   upMaps.{4,5} port5 port6,
   upMaps.{5,5} port6 port6,
   localMaps.{6} port7,
   nextMaps.{6} port7 port8,
   upMaps.{0,6} port1 port7,
   upMaps.{1,6} port2 port7,
   upMaps.{2,6} port3 port7,
   upMaps.{3,6} port4 port7,
   upMaps.{4,6} port5 port7,
   upMaps.{5,6} port6 port7,
   upMaps.{6,6} port7 port7,
   localMaps.{7} port8,
   upMaps.{0,7} port1 port8,
   upMaps.{1,7} port2 port8,
   upMaps.{2,7} port3 port8,
   upMaps.{3,7} port4 port8,
   upMaps.{4,7} port5 port8,
   upMaps.{5,7} port6 port8,
   upMaps.{6,7} port7 port8,
   upMaps.{7,7} port8 port8]

def broadcasts (l : List Message) := l.map fun m => post.{9} m

end
end Dovetail.Code

/- DovetailCapacity.lean -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! A fixed finite set of allocation scripts. An instruction reads and
writes the local stack of its own script, never a competing script.
Each script receives a 32-bit address space. An empty or ill-typed
answer reserves no extra room. -/

open Fusion.Dot

def keys : List Index :=
  [ULift.{8} Unit,ULift.{8} Empty,Count,Mark,ULift.{8} Bool,ULift.{8} Int]

def numerals : List Message :=
  [point (port0.send ()),point (port0.send true),point (port0.send false),
   point (port0.send 0),point (port0.send 1),point (port0.send True),
   point (port0.send False),send1 port0 port0 Nat.succ,send1 port0 port0 Nat.pred,
   send2 port0 Nat.add,send2 port0 Nat.mul,send2 port0 Nat.sub,
   send2 port0 Nat.div,send2 port0 Nat.mod,send2 port0 Nat.pow,
   send2 port0 (min : Nat → Nat → Nat),send2 port0 (max : Nat → Nat → Nat),
   send2 port0 (fun a b : Nat => a < b),send2 port0 (fun a b : Nat => a ≤ b),
   send1 port0 port0 (fun p : Prop => decide p),
   point (fun i : Count => (List.range i.down).map (fun x => ULift.up.{8} x))] ++
  seed.low.map (fun A => send1 port0 port1 (@bundle A))

def samples : List Tagged.{0} :=
  [bundle (),bundle true,bundle false,bundle True,bundle False,
   bundle 0,bundle 1,bundle ([] : List Nat)]

def spaces : List Tagged.{1} :=
  [bundle Unit,bundle Bool,bundle Nat,bundle Int,bundle Prop,bundle Empty]

def devices : List Op :=
  (keys.map fun k => post.{9} k) ++ broadcasts numerals ++
  broadcasts (samples.map fun x => point (port1.send x)) ++
  broadcasts (spaces.map fun x => point (port2.send x)) ++ broadcasts bands.flatten

def operations (p : Pool) := dictionary p ++ arithmetic ++ ports ++ containers ++ devices

def level : Nat := 32
def depth : Nat := 2^level
def alphabet := operations (pools level)

def execute (l : List Op) (s : Stack) := l.foldl (fun a op => op a) s

def request (l : List Op) :=
  match execute l [] with
  | [] => 0
  | f :: _ => if h : ∃ n : Nat, tag.{0} n = f [] then choose h else 0

def pages := words alphabet depth

def allocation (l : List (List Op)) := 1 + (l.map request).sum

def width := allocation pages

end
end Dovetail.Code

/- ColorDovetail.lean -/
namespace TreeColors

/-- The complete binary history of a finite universal dovetailer. -/
noncomputable def hundredSixthEntry : Nat := Dovetail.record Dovetail.Code.width

end TreeColors

#check TreeColors.hundredSixthEntry
#print axioms TreeColors.hundredSixthEntry
