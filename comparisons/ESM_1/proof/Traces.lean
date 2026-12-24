import Interaction


/- DovetailMachine -/
namespace Dovetail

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

/- DovetailRounds -/
namespace Dovetail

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

/- DovetailClose -/
namespace Dovetail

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

/- DovetailDecoder -/
namespace Dovetail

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

/- DovetailSlots -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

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

/- DovetailCards -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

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

/- DovetailMessages -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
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

/- DovetailConstructors -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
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

/- DovetailMedia -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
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

/- DovetailCapacity -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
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

/- ColorDovetail -/
namespace TreeColors

/-- The complete binary history of a finite universal dovetailer. -/
noncomputable def hundredSixthEntry : Nat := Dovetail.record Dovetail.Code.width
end TreeColors

/- DovetailTypes -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

def inside (A : Type u) [Track.{u}] (p : Pool) := A ∈ Track.types.{u} p

class Layer.{i} [Track.{i}] : Prop where
  keep : ∀ {p} {A : Type i}, inside A p → inside A (enrich p)
  list : ∀ {p} {A : Type i}, inside A p → inside (List A) (enrich p)
  one : ∀ {p} {A : Type i} {o}, inside A p → o ∈ oneSort A → o ∈ dictionary p

class Edge.{i,j} [Track.{i}] [Track.{j}] [Track.{max i j}] : Prop where
  arr : ∀ {p} {A : Type i} {B : Type j},
    inside.{i} A p → inside.{j} B p → inside.{max i j} (A → B) (enrich p)
  two : ∀ {p} {A : Type i} {B : Type j} {o},
    inside.{i} A p → inside.{j} B p → o ∈ twoSorts.{i,j} A B → o ∈ dictionary p

theorem arrIn {l : List (Type u)} {r : List (Type v)} {A B} (a : A ∈ l) (b : B ∈ r) :
    (A → B) ∈ arrowsAt l r :=
  List.mem_flatMap.mpr ⟨_,a,List.mem_map_of_mem b⟩

theorem pairIn [Track.{u}] [Track.{v}] [Track.{max u v}]
    {l : List (Type u)} {r : List (Type v)} {A B} {o}
    (a : A ∈ l) (b : B ∈ r) (w : o ∈ twoSorts.{u,v} A B) :
    o ∈ twoBanks.{u,v} l r :=
  List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr ⟨_,b,w⟩⟩

instance : Layer.{0} where
  keep {p A} h := by
    show A ∈ (enrich p).low
    simp only [enrich,List.mem_append]
    exact .inl (.inl h)
  list {p A} h := by
    show List A ∈ (enrich p).low
    simp only [enrich,List.mem_append]
    exact .inl (.inr (List.mem_map_of_mem h))
  one {p A o} h w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨_,h,w⟩))))))

instance : Layer.{9} where
  keep {p A} h := by
    show A ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inl (.inl (.inl h)))
  list {p A} h := by
    show List A ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map_of_mem h))))
  one {p A o} h w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨_,h,w⟩)))))

instance : Edge.{0,0} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).low
    simp only [enrich,List.mem_append]
    exact .inr (arrIn a b)
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inl (.inr (pairIn.{0,0} a b w))))

instance : Edge.{0,9} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inl (.inr (arrIn a b)))
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inr (pairIn.{0,9} a b w)))

instance : Edge.{9,0} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inr (arrIn a b))
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inr (pairIn.{9,0} a b w))

instance : Edge.{9,9} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inr (arrIn a b)
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inr (pairIn.{9,9} a b w)
end
end Dovetail.Code

/- DovetailForms -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

class Grade (A : Type u) [Track.{u}] where
  height : Nat
  mem : inside A (pools height)
attribute [local irreducible] pools

theorem retains [Track.{u}] [Layer.{u}] {A : Type u} {m n}
    (h : inside A (pools m)) (a : m ≤ n) : inside A (pools n) := by
  induction a with
  | refl => exact h
  | step _ ih => rw [pools]; exact Layer.keep ih

instance : Grade Nat where
  height := 0
  mem := by
    rw [pools]
    show Nat ∈ seed.low
    exact List.mem_cons_self

instance : Grade Bool where
  height := 0
  mem := by
    rw [pools]
    show Bool ∈ seed.low
    exact List.mem_cons_of_mem _ (List.mem_cons_self)

instance : Grade Prop where
  height := 0
  mem := by
    rw [pools]
    show Prop ∈ seed.low
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))

instance : Grade (Type 8) where
  height := 0
  mem := by
    rw [pools]
    show (Type 8) ∈ seed.high
    exact List.mem_cons_self

instance : Grade Message where
  height := 0
  mem := by
    rw [pools]
    show Message ∈ seed.high
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))

instance lists {A : Type u} [Track.{u}] [Layer.{u}] [a : Grade A] : Grade (List A) where
  height := a.height + 1
  mem := by rw [pools];exact Layer.list a.mem

instance maps {A : Type u} {B : Type v} [Track.{u}] [Track.{v}] [Track.{max u v}]
    [Layer.{u}] [Layer.{v}] [Edge.{u,v}] [a : Grade.{u} A] [b : Grade.{v} B] :
    Grade.{max u v} (A → B) where
  height := max a.height b.height + 1
  mem := by
    rw [pools]
    exact Edge.arr.{u,v} (retains.{u} a.mem (Nat.le_max_left _ _))
      (retains.{v} b.mem (Nat.le_max_right _ _))

def Fits (A : Type u) [Track.{u}] := inside A (pools level)

theorem fits (A : Type u) [Track.{u}] [Layer.{u}] [h : Grade A]
    (d : h.height ≤ level := by decide) : Fits A := retains h.mem d

theorem singleOp {A : Type u} [Track.{u}] [Layer.{u}] {o} (i : Fits A)
    (w : o ∈ oneSort A) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inl (.inl (Layer.one i w))))

theorem doubleOp {A : Type u} {B : Type v} [Track.{u}] [Track.{v}]
    [Track.{max u v}] [Edge.{u,v}] {o} (a : Fits.{u} A) (b : Fits.{v} B)
    (w : o ∈ twoSorts.{u,v} A B) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inl (.inl (Edge.two.{u,v} a b w))))
end
end Dovetail.Code

/- DovetailCover -/
namespace Dovetail

theorem memPairs {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨a,b⟩
  simp [pairs]

theorem memWords {α : Type _} {xs : List α} {w : List α} {n} :
    w ∈ words xs n ↔ w.length = n ∧ ∀ x ∈ w, x ∈ xs := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp only [words,List.mem_flatMap,List.mem_map,List.cons.injEq]
      constructor
      · rintro ⟨x,h,y,p,rfl,rfl⟩
        obtain ⟨m,q⟩ := ih.mp p
        exact ⟨congrArg Nat.succ m,by simpa using And.intro h q⟩
      · rintro ⟨m,p⟩
        exact ⟨a,p a List.mem_cons_self,w,ih.mpr ⟨Nat.succ.inj m,
          fun x h => p x (List.mem_cons_of_mem _ h)⟩,rfl,rfl⟩

theorem bitIn (b : Bool) : b ∈ bits := by cases b <;> decide

theorem memAct {q} {d : Action} : d ∈ actions q ↔ d.legal q := by
  cases d with
  | halt => simp [actions,Action.legal]
  | go b r t =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h
      obtain ⟨k,h,u⟩ := List.mem_flatMap.mp h
      obtain ⟨p,_,e⟩ := List.mem_map.mp u
      cases e
      exact List.mem_range.mp h
    · intro h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr h,
        List.mem_map.mpr ⟨(b,r),memPairs.mpr ⟨bitIn b,bitIn r⟩,rfl⟩⟩)

theorem memTables {q} {m : Machine} :
    m ∈ tables q ↔ m.length = q ∧ ∀ d ∈ m, d.1.legal q ∧ d.2.legal q := by
  simp only [tables,memWords,memPairs,memAct]

theorem memBatch {p : Job} {n} : p ∈ batch n ↔ p.valid ∧ p.cost = n := by
  constructor
  · intro e
    obtain ⟨q,x,l⟩ := List.mem_flatMap.mp e
    obtain ⟨m,t,y⟩ := List.mem_flatMap.mp l
    obtain ⟨w,v,rfl⟩ := List.mem_map.mp y
    obtain ⟨r,b⟩ := memTables.mp t
    have a := (memWords.mp v).1
    have c := List.mem_range.mp x
    refine ⟨?_,?_⟩
    · unfold Job.valid
      dsimp
      rwa [r]
    · change m.length + w.length = n
      omega
  · rintro ⟨e,rfl⟩
    refine List.mem_flatMap.mpr ⟨p.code.length,List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)),?_⟩
    exact List.mem_flatMap.mpr ⟨p.code,memTables.mpr ⟨rfl,e⟩,
      List.mem_map.mpr ⟨p.input,memWords.mpr ⟨by simp [Job.cost],fun b _ => bitIn b⟩,rfl⟩⟩

theorem memRoster {p : Job} {r} : p ∈ roster r ↔ p.valid ∧ p.cost < r := by
  induction r with
  | zero => simp [roster]
  | succ r ih =>
    rw [roster,List.mem_append,ih,memBatch,← and_or_left]
    exact and_congr_right fun _ => by omega
end Dovetail

/- DovetailCompiler -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

def legal (l : List Op) := ∀ o ∈ l, o ∈ alphabet

def Makes (x : Wire) (k : Nat) :=
  ∃ l : List Op, legal l ∧ l.length ≤ k ∧ ∀ s, execute l s = x :: s

def Has {I : Type w} {A : Type u} [Track.{u}] (s : I → Context) (f : I → A) (k : Nat) :=
  ∃ x, Makes x k ∧ ∀ i, x (s i) = tag (f i)

def home : Context → Context := id

abbrev Knows {A : Type u} [Track.{u}] (x : A) := Has home (fun _ => x)

def extend (s : I → Context) (A : Type u) [Track.{u}] : I × A → Context :=
  fun i => tag i.2 :: s i.1
attribute [local irreducible] alphabet pools pages
variable {I : Type w} {k n : Nat} {s : I → Context} {x y : Wire}

theorem readTag [Track.{u}] {A : Type u} {f : A → Cell} (x : A) :
    read A (tag x) f = f x := by
  have h : ∃ a : A, tag a = tag x := ⟨x,rfl⟩
  rw [read,dite_eq_left h]
  exact congrArg f (Track.inj (choose_spec h))

theorem legal.join {a b : List Op} (p : legal a) (q : legal b) : legal (a ++ b) := by
  intro o w
  exact (List.mem_append.mp w).elim (p o) (q o)

theorem legalOne {o : Op} (a : o ∈ alphabet) : legal [o] :=
  fun _ h => (List.mem_singleton.mp h).symm ▸ a

theorem execAdd (a b : List Op) (s : Stack) :
    execute (a ++ b) s = execute b (execute a s) := List.foldl_append

theorem Makes.first {o} (h : o ∈ alphabet) (e : ∀ s : Stack, o s = x :: s) :
    Makes x 1 := ⟨[o],legalOne h,Nat.le_refl _,e⟩

theorem Makes.one {o : Op} {z} (p : Makes x n) (h : o ∈ alphabet)
    (e : ∀ s : Stack, o (x :: s) = z :: s) : Makes z (n+1) := by
  obtain ⟨a,l,b,r⟩ := p
  refine ⟨a ++ [o],l.join (legalOne h),?_,fun s => ?_⟩
  · rw [List.length_append,List.length_singleton]
    exact Nat.succ_le_succ b
  · rw [execAdd,r];exact e _

theorem Makes.two {o : Op} {z} (p : Makes x n) (q : Makes y k) (h : o ∈ alphabet)
    (e : ∀ s : Stack, o (y :: x :: s) = z :: s) : Makes z (n+k+1) := by
  obtain ⟨a,l,b,r⟩ := p
  obtain ⟨d,j,c,t⟩ := q
  refine ⟨a ++ d ++ [o],(l.join j).join (legalOne h),?_,fun s => ?_⟩
  · rw [List.length_append,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (Nat.add_le_add b c)
  · rw [execAdd,execAdd,r,t];exact e _

theorem initial {o} (h : o ∈ ([id,fetch,shift] : List Op)) : o ∈ alphabet := by
  simp only [alphabet,operations,dictionary,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h)))))))))

theorem Has.budget {A : Type u} [Track.{u}] {f : I → A} (a : Has s f n) (l : n ≤ k) :
    Has s f k := by
  obtain ⟨x,⟨p,e,h,w⟩,b⟩ := a
  exact ⟨x,⟨p,e,Nat.le_trans h l,w⟩,b⟩

theorem Has.same {A : Type u} [Track.{u}] {f g : I → A} (a : Has s f n)
    (e : ∀ i, f i = g i) : Has s g n := (funext e) ▸ a

theorem Has.pull {A : Type u} [Track.{u}] {f : I → A} (a : Has s f n)
    (B : Type v) [Track.{v}] :
    Has.{u,_} (extend s B) (fun i => f i.1) (n+1) := by
  obtain ⟨x,p,w⟩ := a
  exact ⟨fun e => x e.tail,p.one (initial (o:=shift) (by simp)) (fun _ => rfl),fun i => w i.1⟩

theorem variableHere (s : I → Context) (A : Type u) [Track.{u}] :
    Has (extend s A) (fun i => i.2) 1 :=
  ⟨fun e => e.headD .dead,Makes.first (initial (o:=fetch) (by simp)) (fun _ => rfl),fun _ => rfl⟩

theorem atom {A : Type u} [Track.{u}] {a : A} (p : post a ∈ alphabet) :
    Knows a 1 :=
  ⟨fun _ => tag a,Makes.first p (fun _ => rfl),fun _ => rfl⟩

theorem Knows.any {A : Type u} [Track.{u}] {a : A} (p : Knows a n)
    (s : I → Context) : Has s (fun _ => a) n := by
  obtain ⟨x,h,b⟩ := p
  exact ⟨x,h,fun i => b (s i)⟩
end
end Dovetail.Code

/- DovetailApplication -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
variable {I : Type w} {s : I → Context} {A : Type u} {B : Type v}
  [Track.{u}] [Track.{v}] [Track.{max u v}] [Edge.{u,v}] {m n : Nat}
attribute [local irreducible] alphabet pools pages

theorem Has.call {f : I → A → B} {a : I → A}
    (h : Has.{max u v,_} s f n) (g : Has.{u,_} s a m)
    (p : Fits.{u} A) (q : Fits.{v} B) :
    Has.{v,_} s (fun i => f i (a i)) (n+m+1) := by
  obtain ⟨x,h,l⟩ := h
  obtain ⟨y,g,r⟩ := g
  have e := doubleOp.{u,v} p q (o:=Code.call.{u,v} A B) List.mem_cons_self
  let z := fun c : Context => read.{max u v} (A → B) (x c) fun b =>
    read.{u} A (y c) fun t => tag.{v} (b t)
  refine ⟨z,h.two g e (fun _ => rfl),fun i => ?_⟩
  dsimp only [z]
  rw [l,r,readTag.{max u v},readTag.{u}]

theorem Has.lam {f : I → A → B}
    (h : Has.{v,_} (extend s A) (fun i => f i.1 i.2) n)
    (p : Fits.{u} A) (q : Fits.{v} B) :
    Has.{max u v,_} s f (n+1) := by
  obtain ⟨x,h,a⟩ := h
  have e := doubleOp.{u,v} p q (o:=close.{u,v} A B)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  let z := fun c : Context =>
    if l : ∃ g : A → B, ∀ x', tag.{v} (g x') = x (tag.{u} x' :: c) then
      tag.{max u v} (choose l) else Cell.dead
  refine ⟨z,h.one e (fun _ => rfl),fun i => ?_⟩
  have l : ∃ g : A → B, ∀ x', tag.{v} (g x') = x (tag.{u} x' :: s i) :=
    ⟨f i,fun b => (a (i,b)).symm⟩
  have same : choose l = f i :=
    funext fun b => Track.inj.{v} ((choose_spec l b).trans (a (i,b)))
  dsimp only [z]
  rw [dite_eq_left l,same]
end
end Dovetail.Code

/- DovetailPayment -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools depth

theorem waitLegal (n : Nat) : legal (List.replicate n id) := by
  intro a h
  have e := (List.mem_replicate.mp h).2
  rw [e]
  exact initial List.mem_cons_self

theorem waitRuns (n : Nat) (s : Stack) : execute (List.replicate n id) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,execute,List.foldl_cons]
    exact ih

theorem Knows.padScript {n k d : Nat} (x : Knows.{0} n k) (e : k ≤ d) :
    ∃ p ∈ words alphabet d, request p = n := by
  obtain ⟨wire,⟨l,v,h,u⟩,w⟩ := x
  let pad := d - l.length
  let p : List Op := l ++ List.replicate pad id
  have g : p ∈ words alphabet d := by
    rw [memWords]
    refine ⟨?_,v.join (waitLegal pad)⟩
    rw [List.length_append,List.length_replicate]
    exact Nat.add_sub_of_le (Nat.le_trans h e)
  have a : execute p [] = [wire] := by rw [execAdd,waitRuns,u]
  have r : ∃ b : Nat, tag.{0} b = wire [] := ⟨n,(w []).symm⟩
  refine ⟨p,g,?_⟩
  rw [request,a]
  dsimp only
  rw [dite_eq_left r]
  exact Track.inj.{0} ((choose_spec r).trans (w []))

theorem Knows.allocates {n k : Nat} (x : Knows.{0} n k) (e : k ≤ depth) :
    ∃ p ∈ pages, request p = n := x.padScript e

theorem paid {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | e
    · rw [e]
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem covers {n : Nat} {l : List (List Op)} (h : ∃ p ∈ l, request p = n) :
    n < allocation l := by
  unfold allocation
  obtain ⟨p,h,rfl⟩ := h
  rw [Nat.add_comm]
  exact Nat.lt_succ_of_le (paid (List.mem_map_of_mem (f:=request) h))

/-- One verified script supplies a lower bound on the entire allocation.
No assumption that it is the largest contributor is needed. -/
theorem Knows.funded {n k : Nat} (x : Knows.{0} n k) (e : k ≤ depth) : n < width :=
  covers (l:=pages) (x.allocates e)
end
end Dovetail.Code

/- DovetailAssembly -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages

theorem app00 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 0}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{0,_} s f n)
    (h : Has.{0,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{0,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{0,0} g h (fits A d) (fits B e)

theorem lam00 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 0}
    {g : I × A → B} {n} (h : Has.{0,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{0,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{0,0} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem app09 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 9}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{9,_} s f n)
    (h : Has.{0,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{0,9} g h (fits A d) (fits B e)

theorem lam09 {I : Type w} {s : I → Context} {A : Type 0} {B : Type 9}
    {g : I × A → B} {n} (h : Has.{9,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{0,9} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem app90 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 0}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{9,_} s f n)
    (h : Has.{9,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{0,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{9,0} g h (fits A d) (fits B e)

theorem lam90 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 0}
    {g : I × A → B} {n} (h : Has.{0,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{9,0} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem app99 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 9}
    {f : I → A → B} {x : I → A} {m n} (g : Has.{9,_} s f n)
    (h : Has.{9,_} s x m) [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i => f i (x i)) (n+m+1) :=
  Has.call.{9,9} g h (fits A d) (fits B e)

theorem lam99 {I : Type w} {s : I → Context} {A : Type 9} {B : Type 9}
    {g : I × A → B} {n} (h : Has.{9,_} (extend s A) g n)
    [a : Grade A] [b : Grade B]
    (d : a.height ≤ level := by decide) (e : b.height ≤ level := by decide) :
    Has.{9,_} s (fun i x => g (i,x)) (n+1) :=
  Has.lam.{9,9} (f:=fun i x => g (i,x)) h (fits A d) (fits B e)

theorem arith {o : Op} (h : o ∈ arithmetic) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inl (.inr h)))

theorem ported {o : Op} (h : o ∈ ports) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inl (.inr h))

theorem stored {o : Op} (h : o ∈ containers) : o ∈ alphabet := by
  simp only [alphabet,operations,List.mem_append]
  exact .inl (.inr h)

theorem device {o : Op} (h : o ∈ devices) : o ∈ alphabet :=
  by rw [alphabet,operations]; exact List.mem_append_right _ h

theorem castKey {A : Index} (h : A ∈ keys) : Knows.{9} A 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inl (.inl (.inl (List.mem_map_of_mem h))))

theorem castNum {x : Message} (h : x ∈ numerals) : Knows.{9} x 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map_of_mem h))))

theorem castSmall {x} (h : x ∈ samples) : Knows.{9} (Fusion.Dot.point (port1.send x)) 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inl (.inr (List.mem_map_of_mem (List.mem_map_of_mem h))))

theorem castType {x} (h : x ∈ spaces) : Knows.{9} (Fusion.Dot.point (port2.send x)) 1 := by
  apply atom
  apply device
  simp only [devices,List.mem_append]
  exact .inl (.inr (List.mem_map_of_mem (List.mem_map_of_mem h)))

theorem castBand {x} {l} (e : x ∈ l) (h : l ∈ bands) : Knows.{9} x 1 :=
  atom (device (List.mem_append_right _
    (List.mem_map_of_mem (List.mem_flatten.mpr ⟨l,h,e⟩))))
end
end Dovetail.Code

/- DovetailBase -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasZero : Knows.{0} ((0:Nat)) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=0) rfl))

theorem hasOne : Knows.{0} ((1:Nat)) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=1) rfl))

theorem hasTwo : Knows.{0} ((2:Nat)) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=2) rfl))

theorem hasInc : Knows.{0} (Nat.succ) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=3) rfl))

theorem hasAdd : Knows.{0} (Nat.add) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=4) rfl))

theorem hasSub : Knows.{0} (Nat.sub) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=5) rfl))

theorem hasMul : Knows.{0} (Nat.mul) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=6) rfl))

theorem hasDiv : Knows.{0} (Nat.div) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=7) rfl))

theorem hasMod : Knows.{0} (Nat.mod) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=8) rfl))

theorem hasPow : Knows.{0} (Nat.pow) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=9) rfl))

theorem hasMax : Knows.{0} (max : Nat → Nat → Nat) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=10) rfl))

theorem hasLe : Knows.{0} (Nat.le) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=12) rfl))

theorem hasLt : Knows.{0} (Nat.lt) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=13) rfl))

theorem hasRange : Knows.{0} (List.range) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=14) rfl))

theorem hasSum : Knows.{0} (fun l : List Nat => l.sum) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=15) rfl))

theorem hasNot : Knows.{0} (Not) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=16) rfl))

theorem hasAnd : Knows.{0} (And) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=17) rfl))

theorem hasOr : Knows.{0} (Or) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=18) rfl))

theorem hasYes : Knows.{0} (True) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=19) rfl))

theorem hasNo : Knows.{0} (False) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=20) rfl))

theorem hasTt : Knows.{0} (true) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=21) rfl))

theorem hasFf : Knows.{0} (false) 1 :=
  atom.{0} (arith (List.mem_of_getElem? (i:=22) rfl))
end
end Dovetail.Code

/- DovetailBasis -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

theorem hasBlank : Knows.{9} (blank) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=0) rfl))

theorem hasSpace : Knows.{9} (space) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=1) rfl))

theorem hasPair : Knows.{9} (pair) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=2) rfl))

theorem hasUnpair : Knows.{9} (byPair) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=3) rfl))

theorem hasUnspace : Knows.{9} (bySpace) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=4) rfl))

theorem hasUnval : Knows.{9} (byValue) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=5) rfl))

theorem hasReadT : Knows.{9} (typeOr) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=6) rfl))

theorem hasApplyTm : Knows.{9} (evalAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=7) rfl))

theorem hasSection : Knows.{9} (sectionAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=8) rfl))

theorem hasRealize : Knows.{9} (realize) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=9) rfl))

theorem hasAssemble : Knows.{9} (assemble) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=10) rfl))

theorem hasPick : Knows.{9} (chooseAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=11) rfl))

theorem hasAll : Knows.{9} (allAt) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=12) rfl))

theorem hasRel : Knows.{9} (restrict) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=13) rfl))

theorem hasCheck : Knows.{9} (constrain) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=14) rfl))

theorem hasProject : Knows.{9} (project) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=15) rfl))

theorem hasReadN : Knows.{9} (countCase) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=16) rfl))

theorem hasNumber : Knows.{9} (putCount) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=17) rfl))

theorem hasTest : Knows.{9} (putMark) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=18) rfl))

theorem hasArrow : Knows.{9} (arrow) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=19) rfl))

theorem hasFamily : Knows.{9} (family) 1 :=
  atom.{9} (ported (List.mem_of_getElem? (i:=20) rfl))

theorem hasProd : Knows.{9} (product) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=0) rfl))

theorem hasEither : Knows.{9} (either) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=1) rfl))

theorem hasJoin : Knows.{9} (join) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=2) rfl))

theorem hasFirst : Knows.{9} (first) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=3) rfl))

theorem hasSecond : Knows.{9} (second) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=4) rfl))

theorem hasInl : Knows.{9} (inl) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=5) rfl))

theorem hasInr : Knows.{9} (inr) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=6) rfl))

theorem hasList : Knows.{9} (@List.{8}) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=7) rfl))

theorem hasEmpty : Knows.{9} (empty) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=8) rfl))

theorem hasPrepend : Knows.{9} (prepend) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=9) rfl))

theorem hasLen : Knows.{9} (len) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=10) rfl))

theorem hasCat : Knows.{9} (cat) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=11) rfl))

theorem hasMem : Knows.{9} (mem) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=12) rfl))

theorem hasGet : Knows.{9} (get) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=13) rfl))

theorem hasKeep : Knows.{9} (keep) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=14) rfl))

theorem hasMap : Knows.{9} (map) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=15) rfl))

theorem hasFlat : Knows.{9} (flat) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=16) rfl))

theorem hasTree : Knows.{9} (Tree) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=17) rfl))

theorem hasLeaf : Knows.{9} (leaf) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=18) rfl))

theorem hasUnaryNode : Knows.{9} (unaryNode) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=19) rfl))

theorem hasFork : Knows.{9} (fork) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=20) rfl))

theorem hasFan : Knows.{9} (fan) 1 :=
  atom.{9} (stored (List.mem_of_getElem? (i:=21) rfl))
end
end Dovetail.Code

/- DovetailLists -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasNilD : Knows.{9} ([] : List Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsD : Knows.{9} (@List.cons Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=1) rfl))

theorem hasHeadD : Knows.{9} (@List.headD Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=4) rfl))

theorem hasTailD : Knows.{9} (@List.tail Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=5) rfl))

theorem hasEqD : Knows.{9} (@Eq Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=7) rfl))

theorem hasCondD : Knows.{9} (@branch Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=9) rfl))

theorem hasLoopD : Knows.{9} (@loop Message) 1 :=
  atom.{9} (singleOp.{9} (fits Message) (List.mem_of_getElem? (i:=10) rfl))

theorem hasNilF : Knows.{9} ([] : List ((List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsF : Knows.{9} (@List.cons ((List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=1) rfl))

theorem hasAppendF : Knows.{9} (@List.append ((List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=2) rfl))

theorem hasNilG : Knows.{9} ([] : List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsG : Knows.{9} (@List.cons (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=1) rfl))

theorem hasLengthG : Knows.{9} (@List.length (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) 1 :=
  atom.{9} (singleOp.{9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (List.mem_of_getElem? (i:=3) rfl))

theorem hasLoopN : Knows.{0} (@loop Nat) 1 :=
  atom.{0} (singleOp.{0} (fits Nat) (List.mem_of_getElem? (i:=10) rfl))

theorem hasChooseR : Knows.{0} (@select (Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Nat)) (List.mem_of_getElem? (i:=8) rfl))

theorem hasEarlierR : Knows.{0} (@earlier (Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Nat)) (List.mem_of_getElem? (i:=11) rfl))

theorem hasLoopR : Knows.{0} (@loop (Nat → Nat)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Nat)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasLoopPool : Knows.{9} (@loop (List ((List Message) → Message))) 1 :=
  atom.{9} (singleOp.{9} (fits (List ((List Message) → Message))) (List.mem_of_getElem? (i:=10) rfl))

theorem hasMapGF : Knows.{9} (@List.map (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message) ((List Message) → Message)) 1 :=
  atom.{9} (doubleOp.{9,9} (fits (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)) (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=2) rfl))

theorem hasMapFN : Knows.{9} (@List.map ((List Message) → Message) Nat) 1 :=
  atom.{9} (doubleOp.{9,0} (fits ((List Message) → Message)) (fits Nat) (List.mem_of_getElem? (i:=2) rfl))

theorem hasMapNN : Knows.{0} (@List.map Nat Nat) 1 :=
  atom.{0} (doubleOp.{0,0} (fits Nat) (fits Nat) (List.mem_of_getElem? (i:=2) rfl))

theorem hasEachF : Knows.{9} (@List.flatMap ((List Message) → Message) ((List Message) → Message)) 1 :=
  atom.{9} (doubleOp.{9,9} (fits ((List Message) → Message)) (fits ((List Message) → Message)) (List.mem_of_getElem? (i:=3) rfl))
end
end Dovetail.Code

/- DovetailLiterals -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasTUnit : Knows.{9} (ULift.{8} Unit) 1 :=
  castKey (List.mem_of_getElem? (i:=0) rfl)

theorem hasTEmpty : Knows.{9} (ULift.{8} Empty) 1 :=
  castKey (List.mem_of_getElem? (i:=1) rfl)

theorem hasTNat : Knows.{9} (ULift.{8} Nat) 1 :=
  castKey (List.mem_of_getElem? (i:=2) rfl)

theorem hasTProp : Knows.{9} (ULift.{8} Prop) 1 :=
  castKey (List.mem_of_getElem? (i:=3) rfl)

theorem hasTBool : Knows.{9} (ULift.{8} Bool) 1 :=
  castKey (List.mem_of_getElem? (i:=4) rfl)

theorem hasCountFn : Knows.{9} (fun f : Nat → Nat => Fusion.Dot.point (fun n : Count => ULift.up.{8} (f n.down))) 20 := by
  let s1 := extend home (Nat → Nat)
  have u0 := hasRealize.any s1
  have u1 := hasTNat.any s1
  have u2 := app99 u0 u1
  have u3 := app99 u2 u1
  let s2 := extend s1 Message
  have u4 := hasReadN.any s2
  have u5 := variableHere s1 Message
  have u6 := app99 u4 u5
  let s3 := extend s2 Nat
  have u7 := hasNumber.any s3
  have u8 := variableHere home (Nat → Nat)
  have u9 := u8.pull Message
  have u10 := u9.pull Nat
  have u11 := variableHere s2 Nat
  have u12 := app00 u10 u11
  have u13 := app09 u7 u12
  have u14 := lam09 u13
  have u15 := app99 u6 u14
  have u16 := lam99 u15
  have u17 := app99 u3 u16
  have u18 := lam09 u17
  refine Has.same u18 ?_
  intro i
  funext f
  dsimp only [realize,graph]
  let g := fun n : Count => ULift.up.{8} (f n.down)
  have e : ∃ k : Count → Count, ∀ j, Fusion.Dot.point (k j) = countCase (.point j) (fun x => putCount (f x)) := by
    exact ⟨g,by intro j; simp [countCase,accept];rfl⟩
  rw [dite_eq_left e]
  congr 1
  funext j
  have h := choose_spec e j
  simp [countCase,accept] at h
  exact (show ∀ a b : Count, Fusion.Dot.point a = Fusion.Dot.point b → a = b from by intro a b u; cases u; rfl) _ _ h
end
end Dovetail.Code

/- DovetailTranslation -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
open Fusion.Dot

@[simp] theorem opened {A : Index} {Z : Type u} (x : A) (d : Z) (f : A → Z) :
    accept A (point x) d f = f x := by simp [accept]

theorem sameRead (A : Index) (d : Message) (k : A → Message) :
    accept A d blank k = Fusion.ifPoint A d k := by
  unfold Fusion.ifPoint
  split
  next h =>
    conv => lhs; arg 2; rw [← choose_spec h]
    exact opened _ _ _
  next h =>
    cases d with
    | point x =>
      rw [accept]
      split
      next e => cases e; exact False.elim (h ⟨x,rfl⟩)
      rfl
    | _ => rfl

theorem act {A B : Index} (f : A → B) (x : Message) :
    evalAt A B (point f) x = Fusion.ifPoint A x fun v => point (f v) := by
  rw [evalAt,opened,sameRead]

theorem actPoint {A B : Index} (x : A) (u : Message) :
    evalAt A B u (point x) = Fusion.ifPoint (A → B) u fun g => point (g x) := by
  unfold evalAt
  simp only [opened]
  exact sameRead _ _ _

theorem fieldAt (a : Fusion.Particle) (s : Fusion.Samples) (i : Nat) :
    typeOr (ULift.{8} Unit) (a (putCount i :: s)) = Fusion.fiber a s i := by
  unfold Fusion.fiber
  change typeOr _ (a (Fusion.natural i :: s)) = _
  cases a (Fusion.natural i :: s) <;> rfl

theorem view (A : Nat → Index) (f i : Message) :
    sectionAt A f i = Fusion.ifPoint ((n : Nat) → A n) f fun g =>
      Fusion.ifPoint Count i fun t => point (g t.down) := by
  simp only [sectionAt,sameRead]
end
end Dovetail.Code

/- DovetailFields -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

theorem hasOneP : Knows.{9} (Fusion.one) 4 := by
  have u0 := variableHere home Message
  have u1 := u0.pull (List Message)
  have u2 := lam99 u1
  have u3 := lam99 u2
  exact u3

theorem hasEmit : Knows.{9} (Fusion.emit) 11 := by
  let s1 := extend home Message
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 ((List Message) → Message)
  have u0 := hasOneP.any s3
  have u1 := variableHere home Message
  have u2 := u1.pull ((List Message) → Message)
  have u3 := u2.pull ((List Message) → Message)
  have u4 := app99 u0 u3
  have u5 := lam99 u4
  have u6 := lam99 u5
  have u7 := lam99 u6
  exact u7

theorem hasTouch : Knows.{9} (Fusion.touch) 14 := by
  let s1 := extend home (Message → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 ((List Message) → Message)
  have u0 := variableHere home (Message → Message)
  have u1 := u0.pull ((List Message) → Message)
  have u2 := u1.pull ((List Message) → Message)
  have u3 := u2.pull (List Message)
  have u4 := variableHere s1 ((List Message) → Message)
  have u5 := u4.pull ((List Message) → Message)
  have u6 := u5.pull (List Message)
  have u7 := variableHere s3 (List Message)
  have u8 := app99 u6 u7
  have u9 := app99 u3 u8
  have u10 := lam99 u9
  have u11 := lam99 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  exact u13

theorem hasCross : Knows.{9} (Fusion.cross) 19 := by
  let s1 := extend home (Message → Message → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 ((List Message) → Message)
  have u0 := variableHere home (Message → Message → Message)
  have u1 := u0.pull ((List Message) → Message)
  have u2 := u1.pull ((List Message) → Message)
  have u3 := u2.pull (List Message)
  have u4 := variableHere s1 ((List Message) → Message)
  have u5 := u4.pull ((List Message) → Message)
  have u6 := u5.pull (List Message)
  have u7 := variableHere s3 (List Message)
  have u8 := app99 u6 u7
  have u9 := app99 u3 u8
  have u10 := variableHere s2 ((List Message) → Message)
  have u11 := u10.pull (List Message)
  have u12 := app99 u11 u7
  have u13 := app99 u9 u12
  have u14 := lam99 u13
  have u15 := lam99 u14
  have u16 := lam99 u15
  have u17 := lam99 u16
  exact u17

theorem hasFirstR : Knows.{9} (Fusion.first) 8 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasHeadD.any s3
  have u1 := variableHere s2 (List Message)
  have u2 := app99 u0 u1
  have u3 := hasBlank.any s3
  have u4 := app99 u2 u3
  have u5 := lam99 u4
  have u6 := lam99 u5
  have u7 := lam99 u6
  exact u7

theorem hasShiftR : Knows.{9} (Fusion.shift) 10 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := variableHere home ((List Message) → Message)
  have u1 := u0.pull ((List Message) → Message)
  have u2 := u1.pull (List Message)
  have u3 := hasTailD.any s3
  have u4 := variableHere s2 (List Message)
  have u5 := app99 u3 u4
  have u6 := app99 u2 u5
  have u7 := lam99 u6
  have u8 := lam99 u7
  have u9 := lam99 u8
  exact u9

theorem hasInvD : Knows.{9} (Fusion.inverseTest) 12 := by
  let s1 := extend home Message
  have u0 := hasTest.any s1
  have u1 := hasNot.any s1
  have u2 := hasEqD.any s1
  have u3 := variableHere home Message
  have u4 := app99 u2 u3
  have u5 := hasYes.any s1
  have u6 := app09 u0 u5
  have u7 := app90 u4 u6
  have u8 := app00 u1 u7
  have u9 := app09 u0 u8
  have u10 := lam99 u9
  exact u10

theorem hasSameD : Knows.{9} (Fusion.same) 10 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasTest.any s2
  have u1 := hasEqD.any s2
  have u2 := variableHere home Message
  have u3 := u2.pull Message
  have u4 := app99 u1 u3
  have u5 := variableHere s1 Message
  have u6 := app90 u4 u5
  have u7 := app09 u0 u6
  have u8 := lam99 u7
  have u9 := lam99 u8
  exact u9

theorem hasByType : Knows.{9} (Fusion.onSpace) 19 := by
  let s1 := extend home (Index → Message)
  have u0 := hasTouch.any s1
  have u1 := hasUnspace.any s1
  have u2 := variableHere home (Index → Message)
  have u3 := app99 u1 u2
  have u4 := app99 u0 u3
  have u5 := lam99 u4
  refine Has.same u5 ?_
  intro c
  funext k a b j
  change bySpace k (a j) = _
  unfold Fusion.onSpace Fusion.touch
  cases a j <;> rfl

theorem hasByTwo : Knows.{9} (Fusion.onPair) 45 := by
  let s1 := extend home (Index → Index → Message)
  have u0 := hasCross.any s1
  let s2 := extend s1 Message
  let s3 := extend s2 Message
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasUnspace.any s4
  have u3 := variableHere home (Index → Index → Message)
  have u4 := u3.pull Message
  have u5 := u4.pull Message
  have u6 := u5.pull Index
  have u7 := u6.pull Index
  have u8 := variableHere s3 Index
  have u9 := u8.pull Index
  have u10 := app99 u7 u9
  have u11 := variableHere s4 Index
  have u12 := app99 u10 u11
  have u13 := lam99 u12
  have u14 := app99 u2 u13
  have u15 := variableHere s2 Message
  have u16 := u15.pull Index
  have u17 := app99 u14 u16
  have u18 := lam99 u17
  have u19 := app99 u1 u18
  have u20 := variableHere s1 Message
  have u21 := u20.pull Message
  have u22 := app99 u19 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  have u25 := app99 u0 u24
  have u26 := lam99 u25
  refine Has.same u26 ?_
  intro c
  funext k a b j
  unfold Fusion.onPair Fusion.cross
  dsimp only
  cases a j <;> cases b j <;> rfl
end
end Dovetail.Code

/- DovetailTests -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

theorem hasArrowsR : Knows.{9} (Fusion.arrows) 22 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasSpace.any s4
  have u3 := hasArrow.any s4
  have u4 := variableHere s2 Index
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := variableHere s3 Index
  have u8 := app99 u6 u7
  have u9 := app99 u2 u8
  have u10 := lam99 u9
  have u11 := app99 u1 u10
  have u12 := variableHere s1 Message
  have u13 := u12.pull Index
  have u14 := app99 u11 u13
  have u15 := lam99 u14
  have u16 := app99 u0 u15
  have u17 := variableHere home Message
  have u18 := u17.pull Message
  have u19 := app99 u16 u18
  have u20 := lam99 u19
  have u21 := lam99 u20
  refine Has.same u21 ?_
  intro c
  funext x y
  dsimp only [Fusion.arrows]
  cases x <;> cases y <;> rfl

theorem hasDecideAtR : Knows.{9} (Fusion.decideAt) 25 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasCondD.any s4
  have u2 := hasEqD.any s4
  have u3 := variableHere home Message
  have u4 := u3.pull Message
  have u5 := u4.pull Message
  have u6 := u5.pull Message
  have u7 := app99 u2 u6
  have u8 := hasTest.any s4
  have u9 := hasYes.any s4
  have u10 := app09 u8 u9
  have u11 := app90 u7 u10
  have u12 := app09 u1 u11
  have u13 := variableHere s2 Message
  have u14 := u13.pull Message
  have u15 := app99 u12 u14
  have u16 := variableHere s3 Message
  have u17 := app99 u15 u16
  have u18 := lam99 u17
  have u19 := lam99 u18
  have u20 := app99 u0 u19
  have u21 := variableHere s1 Message
  have u22 := app99 u20 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  refine Has.same u24 ?_
  intro c
  funext x y
  dsimp only [Fusion.decideAt]
  cases y <;> rfl

theorem hasBindR : Knows.{9} (Fusion.bind) 51 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnpair.any s3
  let s4 := extend s3 Message
  let s5 := extend s4 Message
  have u1 := hasUnspace.any s5
  let s6 := extend s5 Index
  have u2 := hasUnspace.any s6
  let s7 := extend s6 Index
  have u3 := hasRealize.any s7
  have u4 := variableHere s5 Index
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := variableHere s6 Index
  have u8 := app99 u6 u7
  let s8 := extend s7 Message
  have u9 := variableHere s1 ((List Message) → Message)
  have u10 := u9.pull (List Message)
  have u11 := u10.pull Message
  have u12 := u11.pull Message
  have u13 := u12.pull Index
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := hasConsD.any s8
  have u17 := variableHere s7 Message
  have u18 := app99 u16 u17
  have u19 := variableHere s2 (List Message)
  have u20 := u19.pull Message
  have u21 := u20.pull Message
  have u22 := u21.pull Index
  have u23 := u22.pull Index
  have u24 := u23.pull Message
  have u25 := app99 u18 u24
  have u26 := app99 u15 u25
  have u27 := lam99 u26
  have u28 := app99 u8 u27
  have u29 := lam99 u28
  have u30 := app99 u2 u29
  have u31 := variableHere s4 Message
  have u32 := u31.pull Index
  have u33 := app99 u30 u32
  have u34 := lam99 u33
  have u35 := app99 u1 u34
  have u36 := variableHere s3 Message
  have u37 := u36.pull Message
  have u38 := app99 u35 u37
  have u39 := lam99 u38
  have u40 := lam99 u39
  have u41 := app99 u0 u40
  have u42 := variableHere home ((List Message) → Message)
  have u43 := u42.pull ((List Message) → Message)
  have u44 := u43.pull (List Message)
  have u45 := app99 u44 u19
  have u46 := app99 u41 u45
  have u47 := lam99 u46
  have u48 := lam99 u47
  have u49 := lam99 u48
  refine Has.same u49 ?_
  intro c
  funext f g s
  dsimp only [Fusion.bind]
  cases f s with
  | pair x y => cases x <;> cases y <;> rfl
  | _ => rfl

theorem hasEvaluateR : Knows.{9} (Fusion.evaluate) 39 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasUnval.any s5
  let s6 := extend s5 Index
  let s7 := extend s6 Message
  have u3 := hasApplyTm.any s7
  have u4 := variableHere s5 Index
  have u5 := u4.pull Message
  have u6 := app99 u3 u5
  have u7 := variableHere s4 Index
  have u8 := u7.pull Index
  have u9 := u8.pull Message
  have u10 := app99 u6 u9
  have u11 := variableHere s3 Message
  have u12 := u11.pull Index
  have u13 := u12.pull Index
  have u14 := u13.pull Message
  have u15 := app99 u10 u14
  have u16 := variableHere s6 Message
  have u17 := app99 u15 u16
  have u18 := lam99 u17
  have u19 := lam99 u18
  have u20 := app99 u2 u19
  have u21 := variableHere s1 Message
  have u22 := u21.pull Message
  have u23 := u22.pull Message
  have u24 := u23.pull Index
  have u25 := app99 u20 u24
  have u26 := lam99 u25
  have u27 := app99 u1 u26
  have u28 := variableHere s2 Message
  have u29 := u28.pull Message
  have u30 := app99 u27 u29
  have u31 := lam99 u30
  have u32 := lam99 u31
  have u33 := app99 u0 u32
  have u34 := variableHere home Message
  have u35 := u34.pull Message
  have u36 := app99 u33 u35
  have u37 := lam99 u36
  have u38 := lam99 u37
  refine Has.same u38 ?_
  intro c
  funext d y
  dsimp only [Fusion.evaluate]
  cases d with
  | pair t z =>
    cases t with
    | space B =>
      cases y with
      | point x => exact actPoint x z
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem hasEveryR : Knows.{9} (Fusion.every) 37 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u1 := hasTest.any s4
  have u2 := hasAll.any s4
  have u3 := variableHere s3 Index
  have u4 := app99 u2 u3
  let s5 := extend s4 Message
  have u5 := hasEqD.any s5
  have u6 := variableHere s1 ((List Message) → Message)
  have u7 := u6.pull (List Message)
  have u8 := u7.pull Index
  have u9 := u8.pull Message
  have u10 := hasConsD.any s5
  have u11 := variableHere s4 Message
  have u12 := app99 u10 u11
  have u13 := variableHere s2 (List Message)
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := app99 u12 u15
  have u17 := app99 u9 u16
  have u18 := app99 u5 u17
  have u19 := hasTest.any s5
  have u20 := hasYes.any s5
  have u21 := app09 u19 u20
  have u22 := app90 u18 u21
  have u23 := lam90 u22
  have u24 := app90 u4 u23
  have u25 := app09 u1 u24
  have u26 := lam99 u25
  have u27 := app99 u0 u26
  have u28 := variableHere home ((List Message) → Message)
  have u29 := u28.pull ((List Message) → Message)
  have u30 := u29.pull (List Message)
  have u31 := app99 u30 u13
  have u32 := app99 u27 u31
  have u33 := lam99 u32
  have u34 := lam99 u33
  have u35 := lam99 u34
  refine Has.same u35 ?_
  intro c
  funext f g s
  dsimp only [Fusion.every]
  cases f s <;> rfl

theorem hasSingletonR : Knows.{9} (Fusion.singleton) 35 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u1 := hasPick.any s4
  have u2 := variableHere s3 Index
  have u3 := app99 u1 u2
  let s5 := extend s4 Message
  have u4 := hasEqD.any s5
  have u5 := variableHere s1 ((List Message) → Message)
  have u6 := u5.pull (List Message)
  have u7 := u6.pull Index
  have u8 := u7.pull Message
  have u9 := hasConsD.any s5
  have u10 := variableHere s4 Message
  have u11 := app99 u9 u10
  have u12 := variableHere s2 (List Message)
  have u13 := u12.pull Index
  have u14 := u13.pull Message
  have u15 := app99 u11 u14
  have u16 := app99 u8 u15
  have u17 := app99 u4 u16
  have u18 := hasTest.any s5
  have u19 := hasYes.any s5
  have u20 := app09 u18 u19
  have u21 := app90 u17 u20
  have u22 := lam90 u21
  have u23 := app99 u3 u22
  have u24 := lam99 u23
  have u25 := app99 u0 u24
  have u26 := variableHere home ((List Message) → Message)
  have u27 := u26.pull ((List Message) → Message)
  have u28 := u27.pull (List Message)
  have u29 := app99 u28 u12
  have u30 := app99 u25 u29
  have u31 := lam99 u30
  have u32 := lam99 u31
  have u33 := lam99 u32
  refine Has.same u33 ?_
  intro c
  funext f g s
  dsimp only [Fusion.singleton]
  cases f s <;> rfl
end
end Dovetail.Code

/- DovetailProducts -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

theorem hasPairSpaceR : Knows.{9} (Fusion.pairSpace) 22 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasSpace.any s4
  have u3 := hasProd.any s4
  have u4 := variableHere s2 Index
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := variableHere s3 Index
  have u8 := app99 u6 u7
  have u9 := app99 u2 u8
  have u10 := lam99 u9
  have u11 := app99 u1 u10
  have u12 := variableHere s1 Message
  have u13 := u12.pull Index
  have u14 := app99 u11 u13
  have u15 := lam99 u14
  have u16 := app99 u0 u15
  have u17 := variableHere home Message
  have u18 := u17.pull Message
  have u19 := app99 u16 u18
  have u20 := lam99 u19
  have u21 := lam99 u20
  refine Has.same u21 ?_
  intro c
  funext x y
  dsimp only [Fusion.pairSpace]
  cases x <;> cases y <;> rfl

theorem hasPairPointR : Knows.{9} (Fusion.pairPoint) 32 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasUnval.any s4
  let s5 := extend s4 Index
  let s6 := extend s5 Message
  have u2 := hasJoin.any s6
  have u3 := variableHere s2 Index
  have u4 := u3.pull Message
  have u5 := u4.pull Index
  have u6 := u5.pull Message
  have u7 := app99 u2 u6
  have u8 := variableHere s4 Index
  have u9 := u8.pull Message
  have u10 := app99 u7 u9
  have u11 := variableHere s3 Message
  have u12 := u11.pull Index
  have u13 := u12.pull Message
  have u14 := app99 u10 u13
  have u15 := variableHere s5 Message
  have u16 := app99 u14 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  have u19 := app99 u1 u18
  have u20 := variableHere s1 Message
  have u21 := u20.pull Index
  have u22 := u21.pull Message
  have u23 := app99 u19 u22
  have u24 := lam99 u23
  have u25 := lam99 u24
  have u26 := app99 u0 u25
  have u27 := variableHere home Message
  have u28 := u27.pull Message
  have u29 := app99 u26 u28
  have u30 := lam99 u29
  have u31 := lam99 u30
  refine Has.same u31 ?_
  intro c
  funext x y
  dsimp only [Fusion.pairPoint]
  cases x <;> cases y <;> try rfl
  simp only [byValue,join,opened]

theorem hasSplitfirst : Knows.{9} (Fusion.splitPoint true) 45 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasUnspace.any s5
  let s6 := extend s5 Index
  have u3 := hasApplyTm.any s6
  have u4 := hasProd.any s6
  have u5 := variableHere s4 Index
  have u6 := u5.pull Index
  have u7 := app99 u4 u6
  have u8 := variableHere s5 Index
  have u9 := app99 u7 u8
  have u10 := app99 u3 u9
  have u11 := app99 u10 u6
  have u12 := hasFirst.any s6
  have u13 := app99 u12 u6
  have u14 := app99 u13 u8
  have u15 := app99 u11 u14
  have u16 := variableHere s1 Message
  have u17 := u16.pull Message
  have u18 := u17.pull Message
  have u19 := u18.pull Index
  have u20 := u19.pull Index
  have u21 := app99 u15 u20
  have u22 := lam99 u21
  have u23 := app99 u2 u22
  have u24 := variableHere s3 Message
  have u25 := u24.pull Index
  have u26 := app99 u23 u25
  have u27 := lam99 u26
  have u28 := app99 u1 u27
  have u29 := variableHere s2 Message
  have u30 := u29.pull Message
  have u31 := app99 u28 u30
  have u32 := lam99 u31
  have u33 := lam99 u32
  have u34 := app99 u0 u33
  have u35 := variableHere home Message
  have u36 := u35.pull Message
  have u37 := app99 u34 u36
  have u38 := lam99 u37
  have u39 := lam99 u38
  refine Has.same u39 ?_
  intro c
  funext x y
  dsimp only [Fusion.splitPoint]
  cases x with
  | pair u v =>
    cases u <;> cases v <;> try rfl
    exact act (@Prod.fst _ _) y
  | _ => rfl

theorem hasSplitsecond : Knows.{9} (Fusion.splitPoint false) 44 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasUnspace.any s5
  let s6 := extend s5 Index
  have u3 := hasApplyTm.any s6
  have u4 := hasProd.any s6
  have u5 := variableHere s4 Index
  have u6 := u5.pull Index
  have u7 := app99 u4 u6
  have u8 := variableHere s5 Index
  have u9 := app99 u7 u8
  have u10 := app99 u3 u9
  have u11 := app99 u10 u8
  have u12 := hasSecond.any s6
  have u13 := app99 u12 u6
  have u14 := app99 u13 u8
  have u15 := app99 u11 u14
  have u16 := variableHere s1 Message
  have u17 := u16.pull Message
  have u18 := u17.pull Message
  have u19 := u18.pull Index
  have u20 := u19.pull Index
  have u21 := app99 u15 u20
  have u22 := lam99 u21
  have u23 := app99 u2 u22
  have u24 := variableHere s3 Message
  have u25 := u24.pull Index
  have u26 := app99 u23 u25
  have u27 := lam99 u26
  have u28 := app99 u1 u27
  have u29 := variableHere s2 Message
  have u30 := u29.pull Message
  have u31 := app99 u28 u30
  have u32 := lam99 u31
  have u33 := lam99 u32
  have u34 := app99 u0 u33
  have u35 := variableHere home Message
  have u36 := u35.pull Message
  have u37 := app99 u34 u36
  have u38 := lam99 u37
  have u39 := lam99 u38
  refine Has.same u39 ?_
  intro c
  funext x y
  dsimp only [Fusion.splitPoint]
  cases x with
  | pair u v =>
    cases u <;> cases v <;> try rfl
    exact act (@Prod.snd _ _) y
  | _ => rfl

theorem hasChainSpaceR : Knows.{9} (Fusion.chainSpace) 11 := by
  let s1 := extend home Message
  have u0 := hasUnspace.any s1
  let s2 := extend s1 Index
  have u1 := hasSpace.any s2
  have u2 := hasList.any s2
  have u3 := variableHere s1 Index
  have u4 := app99 u2 u3
  have u5 := app99 u1 u4
  have u6 := lam99 u5
  have u7 := app99 u0 u6
  have u8 := variableHere home Message
  have u9 := app99 u7 u8
  have u10 := lam99 u9
  refine Has.same u10 ?_
  intro c
  funext x
  dsimp only [Fusion.chainSpace]
  cases x <;> rfl

theorem hasEmptyR : Knows.{9} (Fusion.empty) 3 := by
  have u0 := hasUnspace.any home
  have u1 := hasEmpty.any home
  have u2 := app99 u0 u1
  refine Has.same u2 ?_
  intro c
  funext x
  dsimp only [Fusion.empty]
  cases x <;> rfl

theorem hasInsertR : Knows.{9} (Fusion.insert) 31 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasApplyTm.any s4
  have u2 := hasList.any s4
  have u3 := variableHere s2 Index
  have u4 := u3.pull Message
  have u5 := app99 u2 u4
  have u6 := app99 u1 u5
  have u7 := app99 u6 u5
  have u8 := hasPrepend.any s4
  have u9 := app99 u8 u4
  have u10 := variableHere s3 Message
  have u11 := app99 u9 u10
  have u12 := app99 u7 u11
  have u13 := variableHere s1 Message
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := app99 u12 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  have u19 := app99 u0 u18
  have u20 := variableHere home Message
  have u21 := u20.pull Message
  have u22 := app99 u19 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  refine Has.same u24 ?_
  intro c
  funext x y
  dsimp only [Fusion.insert]
  cases x with
  | point a =>
    simp only [byValue,prepend,opened]
    exact act (List.cons a) y
  | _ => rfl

theorem hasCutR : Knows.{9} (Fusion.cut) 14 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasRel.any s3
  have u2 := variableHere s2 Index
  have u3 := app99 u1 u2
  have u4 := variableHere s1 Message
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := lam99 u6
  have u8 := app99 u0 u7
  have u9 := variableHere home Message
  have u10 := u9.pull Message
  have u11 := app99 u8 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  refine Has.same u13 ?_
  intro c
  funext x p
  dsimp only [Fusion.cut]
  cases x with
  | space a => simp only [bySpace,restrict,sameRead]
  | _ => rfl

theorem hasSelectR : Knows.{9} (Fusion.select) 19 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasCheck.any s4
  have u2 := variableHere s2 Index
  have u3 := u2.pull Message
  have u4 := app99 u1 u3
  have u5 := variableHere home Message
  have u6 := u5.pull Message
  have u7 := u6.pull Index
  have u8 := u7.pull Message
  have u9 := app99 u4 u8
  have u10 := variableHere s3 Message
  have u11 := app99 u9 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  have u14 := app99 u0 u13
  have u15 := variableHere s1 Message
  have u16 := app99 u14 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  refine Has.same u18 ?_
  intro c
  funext p x
  dsimp only [Fusion.select]
  cases x with
  | point a => simp only [byValue,constrain,opened,sameRead]
  | _ => rfl

theorem hasForgetR : Knows.{9} (Fusion.forget) 26 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasProject.any s5
  have u3 := variableHere s4 Index
  have u4 := app99 u2 u3
  have u5 := variableHere s3 Message
  have u6 := u5.pull Index
  have u7 := app99 u4 u6
  have u8 := variableHere s1 Message
  have u9 := u8.pull Message
  have u10 := u9.pull Message
  have u11 := u10.pull Index
  have u12 := app99 u7 u11
  have u13 := lam99 u12
  have u14 := app99 u1 u13
  have u15 := variableHere s2 Message
  have u16 := u15.pull Message
  have u17 := app99 u14 u16
  have u18 := lam99 u17
  have u19 := lam99 u18
  have u20 := app99 u0 u19
  have u21 := variableHere home Message
  have u22 := u21.pull Message
  have u23 := app99 u20 u22
  have u24 := lam99 u23
  have u25 := lam99 u24
  refine Has.same u25 ?_
  intro c
  funext x y
  dsimp only [Fusion.forget]
  cases x with
  | pair v p =>
    cases v with
    | space A => simp only [byPair,bySpace,project,sameRead]
    | _ => rfl
  | _ => rfl
end
end Dovetail.Code

/- DovetailFamilies -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

theorem hasFib : Knows.{9} (Fusion.fiber) 19 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 (List Message)
  let s3 := extend s2 Nat
  have u0 := hasReadT.any s3
  have u1 := hasTUnit.any s3
  have u2 := app99 u0 u1
  have u3 := variableHere home ((List Message) → Message)
  have u4 := u3.pull (List Message)
  have u5 := u4.pull Nat
  have u6 := hasConsD.any s3
  have u7 := hasNumber.any s3
  have u8 := variableHere s2 Nat
  have u9 := app09 u7 u8
  have u10 := app99 u6 u9
  have u11 := variableHere s1 (List Message)
  have u12 := u11.pull Nat
  have u13 := app99 u10 u12
  have u14 := app99 u5 u13
  have u15 := app99 u2 u14
  have u16 := lam09 u15
  have u17 := lam99 u16
  have u18 := lam99 u17
  refine Has.same u18 ?_
  intro _
  funext a s n
  exact fieldAt a s n

theorem hasSeriesR : Knows.{9} (Fusion.series) 32 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasSpace.any s3
  have u1 := hasFamily.any s3
  have u2 := hasFib.any s3
  have u3 := variableHere home ((List Message) → Message)
  have u4 := u3.pull ((List Message) → Message)
  have u5 := u4.pull (List Message)
  have u6 := app99 u2 u5
  have u7 := variableHere s2 (List Message)
  have u8 := app99 u6 u7
  have u9 := app99 u1 u8
  have u10 := app99 u0 u9
  have u11 := lam99 u10
  have u12 := lam99 u11
  have u13 := lam99 u12
  exact u13

theorem hasTabulateR : Knows.{9} (Fusion.tabulate) 44 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasAssemble.any s3
  have u1 := hasFib.any s3
  have u2 := variableHere home ((List Message) → Message)
  have u3 := u2.pull ((List Message) → Message)
  have u4 := u3.pull (List Message)
  have u5 := app99 u1 u4
  have u6 := variableHere s2 (List Message)
  have u7 := app99 u5 u6
  have u8 := app99 u0 u7
  let s4 := extend s3 Nat
  have u9 := variableHere s1 ((List Message) → Message)
  have u10 := u9.pull (List Message)
  have u11 := u10.pull Nat
  have u12 := hasConsD.any s4
  have u13 := hasNumber.any s4
  have u14 := variableHere s3 Nat
  have u15 := app09 u13 u14
  have u16 := app99 u12 u15
  have u17 := u6.pull Nat
  have u18 := app99 u16 u17
  have u19 := app99 u11 u18
  have u20 := lam09 u19
  have u21 := app99 u8 u20
  have u22 := lam99 u21
  have u23 := lam99 u22
  have u24 := lam99 u23
  exact u24

theorem hasInspectR : Knows.{9} (Fusion.inspect) 48 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnpair.any s3
  let s4 := extend s3 Message
  let s5 := extend s4 Message
  have u1 := hasSection.any s5
  have u2 := hasFib.any s5
  have u3 := variableHere home ((List Message) → Message)
  have u4 := u3.pull ((List Message) → Message)
  have u5 := u4.pull (List Message)
  have u6 := u5.pull Message
  have u7 := u6.pull Message
  have u8 := app99 u2 u7
  have u9 := variableHere s2 (List Message)
  have u10 := u9.pull Message
  have u11 := u10.pull Message
  have u12 := app99 u8 u11
  have u13 := app99 u1 u12
  have u14 := variableHere s3 Message
  have u15 := u14.pull Message
  have u16 := app99 u13 u15
  have u17 := variableHere s4 Message
  have u18 := app99 u16 u17
  have u19 := lam99 u18
  have u20 := lam99 u19
  have u21 := app99 u0 u20
  have u22 := variableHere s1 ((List Message) → Message)
  have u23 := u22.pull (List Message)
  have u24 := app99 u23 u9
  have u25 := app99 u21 u24
  have u26 := lam99 u25
  have u27 := lam99 u26
  have u28 := lam99 u27
  refine Has.same u28 ?_
  intro _
  funext a b s
  dsimp only [Fusion.inspect]
  cases b s with
  | pair f i => exact view _ f i
  | _ => rfl

theorem hasAltR : Knows.{9} (Fusion.alternative) 22 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnspace.any s3
  let s4 := extend s3 Index
  have u2 := hasSpace.any s4
  have u3 := hasEither.any s4
  have u4 := variableHere s2 Index
  have u5 := u4.pull Index
  have u6 := app99 u3 u5
  have u7 := variableHere s3 Index
  have u8 := app99 u6 u7
  have u9 := app99 u2 u8
  have u10 := lam99 u9
  have u11 := app99 u1 u10
  have u12 := variableHere s1 Message
  have u13 := u12.pull Index
  have u14 := app99 u11 u13
  have u15 := lam99 u14
  have u16 := app99 u0 u15
  have u17 := variableHere home Message
  have u18 := u17.pull Message
  have u19 := app99 u16 u18
  have u20 := lam99 u19
  have u21 := lam99 u20
  refine Has.same u21 ?_
  intro _
  funext x y
  cases x <;> cases y <;> rfl

theorem hasLeftR : Knows.{9} (Fusion.leftIn) 40 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnval.any s2
  let s3 := extend s2 Index
  let s4 := extend s3 Message
  have u1 := hasUnspace.any s4
  let s5 := extend s4 Index
  have u2 := hasApplyTm.any s5
  have u3 := variableHere s2 Index
  have u4 := u3.pull Message
  have u5 := u4.pull Index
  have u6 := app99 u2 u5
  have u7 := hasEither.any s5
  have u8 := app99 u7 u5
  have u9 := variableHere s4 Index
  have u10 := app99 u8 u9
  have u11 := app99 u6 u10
  have u12 := hasInl.any s5
  have u13 := app99 u12 u5
  have u14 := app99 u13 u9
  have u15 := app99 u11 u14
  have u16 := variableHere s3 Message
  have u17 := u16.pull Index
  have u18 := app99 u15 u17
  have u19 := lam99 u18
  have u20 := app99 u1 u19
  have u21 := variableHere s1 Message
  have u22 := u21.pull Index
  have u23 := u22.pull Message
  have u24 := app99 u20 u23
  have u25 := lam99 u24
  have u26 := lam99 u25
  have u27 := app99 u0 u26
  have u28 := variableHere home Message
  have u29 := u28.pull Message
  have u30 := app99 u27 u29
  have u31 := lam99 u30
  have u32 := lam99 u31
  refine Has.same u32 ?_
  intro _
  funext x y
  cases x <;> cases y <;> try rfl
  simp only [byValue,bySpace,evalAt,either,inl,opened]
  rfl

theorem hasRightR : Knows.{9} (Fusion.rightIn) 39 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasUnval.any s3
  let s4 := extend s3 Index
  let s5 := extend s4 Message
  have u2 := hasApplyTm.any s5
  have u3 := variableHere s3 Index
  have u4 := u3.pull Message
  have u5 := app99 u2 u4
  have u6 := hasEither.any s5
  have u7 := variableHere s2 Index
  have u8 := u7.pull Index
  have u9 := u8.pull Message
  have u10 := app99 u6 u9
  have u11 := app99 u10 u4
  have u12 := app99 u5 u11
  have u13 := hasInr.any s5
  have u14 := app99 u13 u9
  have u15 := app99 u14 u4
  have u16 := app99 u12 u15
  have u17 := variableHere s4 Message
  have u18 := app99 u16 u17
  have u19 := lam99 u18
  have u20 := lam99 u19
  have u21 := app99 u1 u20
  have u22 := variableHere s1 Message
  have u23 := u22.pull Index
  have u24 := app99 u21 u23
  have u25 := lam99 u24
  have u26 := app99 u0 u25
  have u27 := variableHere home Message
  have u28 := u27.pull Message
  have u29 := app99 u26 u28
  have u30 := lam99 u29
  have u31 := lam99 u30
  refine Has.same u31 ?_
  intro _
  funext x y
  cases x <;> cases y <;> try rfl
  simp only [byValue,bySpace,evalAt,either,inr,opened]
  rfl

theorem hasFour : Knows.{9} (Fusion.withFour) 81 := by
  let s1 := extend home (Index → Index → Index → Index → Message)
  let s2 := extend s1 Message
  have u0 := hasUnpair.any s2
  let s3 := extend s2 Message
  let s4 := extend s3 Message
  have u1 := hasUnpair.any s4
  let s5 := extend s4 Message
  let s6 := extend s5 Message
  have u2 := hasUnpair.any s6
  let s7 := extend s6 Message
  let s8 := extend s7 Message
  have u3 := hasUnspace.any s8
  let s9 := extend s8 Index
  have u4 := hasUnspace.any s9
  let s10 := extend s9 Index
  have u5 := hasUnspace.any s10
  let s11 := extend s10 Index
  have u6 := hasUnspace.any s11
  have u7 := variableHere home (Index → Index → Index → Index → Message)
  have u8 := u7.pull Message
  have u9 := u8.pull Message
  have u10 := u9.pull Message
  have u11 := u10.pull Message
  have u12 := u11.pull Message
  have u13 := u12.pull Message
  have u14 := u13.pull Message
  have u15 := u14.pull Index
  have u16 := u15.pull Index
  have u17 := u16.pull Index
  have u18 := u17.pull Index
  have u19 := variableHere s8 Index
  have u20 := u19.pull Index
  have u21 := u20.pull Index
  have u22 := u21.pull Index
  have u23 := app99 u18 u22
  have u24 := variableHere s9 Index
  have u25 := u24.pull Index
  have u26 := u25.pull Index
  have u27 := app99 u23 u26
  have u28 := variableHere s10 Index
  have u29 := u28.pull Index
  have u30 := app99 u27 u29
  have u31 := variableHere s11 Index
  have u32 := app99 u30 u31
  have u33 := lam99 u32
  have u34 := app99 u6 u33
  have u35 := variableHere s7 Message
  have u36 := u35.pull Index
  have u37 := u36.pull Index
  have u38 := u37.pull Index
  have u39 := app99 u34 u38
  have u40 := lam99 u39
  have u41 := app99 u5 u40
  have u42 := variableHere s6 Message
  have u43 := u42.pull Message
  have u44 := u43.pull Index
  have u45 := u44.pull Index
  have u46 := app99 u41 u45
  have u47 := lam99 u46
  have u48 := app99 u4 u47
  have u49 := variableHere s5 Message
  have u50 := u49.pull Message
  have u51 := u50.pull Message
  have u52 := u51.pull Index
  have u53 := app99 u48 u52
  have u54 := lam99 u53
  have u55 := app99 u3 u54
  have u56 := variableHere s4 Message
  have u57 := u56.pull Message
  have u58 := u57.pull Message
  have u59 := u58.pull Message
  have u60 := app99 u55 u59
  have u61 := lam99 u60
  have u62 := lam99 u61
  have u63 := app99 u2 u62
  have u64 := variableHere s3 Message
  have u65 := u64.pull Message
  have u66 := u65.pull Message
  have u67 := app99 u63 u66
  have u68 := lam99 u67
  have u69 := lam99 u68
  have u70 := app99 u1 u69
  have u71 := variableHere s2 Message
  have u72 := u71.pull Message
  have u73 := app99 u70 u72
  have u74 := lam99 u73
  have u75 := lam99 u74
  have u76 := app99 u0 u75
  have u77 := variableHere s1 Message
  have u78 := app99 u76 u77
  have u79 := lam99 u78
  have u80 := lam99 u79
  refine Has.same u80 ?_
  intro _
  funext f x
  cases x with
  | pair p q =>
    cases p with
    | pair i j =>
      cases q with
      | pair k l =>
        cases i <;> try rfl
        cases j <;> try rfl
        cases k <;> cases l <;> rfl
      | _ => cases i <;> cases j <;> rfl
    | _ => rfl
  | _ => rfl
end
end Dovetail.Code

/- DovetailLoop -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

theorem loopEq (s : Nat → Message → Message) (d : Message) (n) :
    loop d s n = Fusion.repeatAt s d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,Fusion.repeatAt,ih]

theorem hasCycleR : Knows.{9} (Fusion.cycle) 53 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 ((List Message) → Message)
  let s3 := extend s2 (List Message)
  have u0 := hasUnpair.any s3
  let s4 := extend s3 Message
  let s5 := extend s4 Message
  have u1 := hasReadN.any s5
  have u2 := variableHere s4 Message
  have u3 := app99 u1 u2
  let s6 := extend s5 Nat
  have u4 := hasLoopD.any s6
  have u5 := variableHere s3 Message
  have u6 := u5.pull Message
  have u7 := u6.pull Nat
  have u8 := app99 u4 u7
  let s7 := extend s6 Nat
  let s8 := extend s7 Message
  have u9 := variableHere s1 ((List Message) → Message)
  have u10 := u9.pull (List Message)
  have u11 := u10.pull Message
  have u12 := u11.pull Message
  have u13 := u12.pull Nat
  have u14 := u13.pull Nat
  have u15 := u14.pull Message
  have u16 := hasConsD.any s8
  have u17 := variableHere s7 Message
  have u18 := app99 u16 u17
  have u19 := hasNumber.any s8
  have u20 := variableHere s6 Nat
  have u21 := u20.pull Message
  have u22 := app09 u19 u21
  have u23 := app99 u16 u22
  have u24 := variableHere s2 (List Message)
  have u25 := u24.pull Message
  have u26 := u25.pull Message
  have u27 := u26.pull Nat
  have u28 := u27.pull Nat
  have u29 := u28.pull Message
  have u30 := app99 u23 u29
  have u31 := app99 u18 u30
  have u32 := app99 u15 u31
  have u33 := lam99 u32
  have u34 := lam09 u33
  have u35 := app99 u8 u34
  have u36 := variableHere s5 Nat
  have u37 := app09 u35 u36
  have u38 := lam09 u37
  have u39 := app99 u3 u38
  have u40 := lam99 u39
  have u41 := lam99 u40
  have u42 := app99 u0 u41
  have u43 := variableHere home ((List Message) → Message)
  have u44 := u43.pull ((List Message) → Message)
  have u45 := u44.pull (List Message)
  have u46 := app99 u45 u24
  have u47 := app99 u42 u46
  have u48 := lam99 u47
  have u49 := lam99 u48
  have u50 := lam99 u49
  refine Has.same u50 ?_
  intro _
  funext a b s
  dsimp only [Fusion.cycle]
  cases a s with
  | pair d i =>
    simp only [byPair,countCase,sameRead,loopEq]
    rfl
  | _ => rfl
end
end Dovetail.Code

/- DovetailArrays -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

theorem hasUnitM : Knows.{9} (point (ULift.up.{8} ())) 1 :=
  castNum (List.mem_of_getElem? (i:=0) rfl)

set_option maxRecDepth 8192 in
theorem hasBasic : Knows.{9} (Fusion.basic) 508 := by
  have u0 := hasConsG.any home
  have u1 := hasFirstR.any home
  have u2 := app99 u0 u1
  have u3 := hasShiftR.any home
  have u4 := app99 u0 u3
  have u5 := hasCross.any home
  have u6 := hasPair.any home
  have u7 := app99 u5 u6
  have u8 := app99 u0 u7
  have u9 := hasArrowsR.any home
  have u10 := app99 u5 u9
  have u11 := app99 u0 u10
  have u12 := hasEvaluateR.any home
  have u13 := app99 u5 u12
  have u14 := app99 u0 u13
  have u15 := hasBindR.any home
  have u16 := app99 u0 u15
  have u17 := hasEmit.any home
  have u18 := hasSpace.any home
  have u19 := hasTNat.any home
  have u20 := app99 u18 u19
  have u21 := app99 u17 u20
  have u22 := app99 u0 u21
  have u23 := hasTProp.any home
  have u24 := app99 u18 u23
  have u25 := app99 u17 u24
  have u26 := app99 u0 u25
  have u27 := hasNumber.any home
  have u28 := hasZero.any home
  have u29 := app09 u27 u28
  have u30 := app99 u17 u29
  have u31 := app99 u0 u30
  have u32 := hasCountFn.any home
  have u33 := hasInc.any home
  have u34 := app09 u32 u33
  have u35 := app99 u17 u34
  have u36 := app99 u0 u35
  have u37 := hasTest.any home
  have u38 := hasYes.any home
  have u39 := app09 u37 u38
  have u40 := app99 u17 u39
  have u41 := app99 u0 u40
  have u42 := hasTouch.any home
  have u43 := hasInvD.any home
  have u44 := app99 u42 u43
  have u45 := app99 u0 u44
  have u46 := hasSameD.any home
  have u47 := app99 u5 u46
  have u48 := app99 u0 u47
  have u49 := hasDecideAtR.any home
  have u50 := app99 u5 u49
  have u51 := app99 u0 u50
  have u52 := hasEveryR.any home
  have u53 := app99 u0 u52
  have u54 := hasSingletonR.any home
  have u55 := app99 u0 u54
  have u56 := hasNilG.any home
  have u57 := app99 u55 u56
  have u58 := app99 u53 u57
  have u59 := app99 u51 u58
  have u60 := app99 u48 u59
  have u61 := app99 u45 u60
  have u62 := app99 u41 u61
  have u63 := app99 u36 u62
  have u64 := app99 u31 u63
  have u65 := app99 u26 u64
  have u66 := app99 u22 u65
  have u67 := app99 u16 u66
  have u68 := app99 u14 u67
  have u69 := app99 u11 u68
  have u70 := app99 u8 u69
  have u71 := app99 u4 u70
  have u72 := app99 u2 u71
  exact u72

set_option maxRecDepth 8192 in
theorem hasStructures : Knows.{9} (Fusion.structures) 601 := by
  have u0 := hasConsG.any home
  have u1 := hasCross.any home
  have u2 := hasPairSpaceR.any home
  have u3 := app99 u1 u2
  have u4 := app99 u0 u3
  have u5 := hasPairPointR.any home
  have u6 := app99 u1 u5
  have u7 := app99 u0 u6
  have u8 := hasSplitfirst.any home
  have u9 := app99 u1 u8
  have u10 := app99 u0 u9
  have u11 := hasSplitsecond.any home
  have u12 := app99 u1 u11
  have u13 := app99 u0 u12
  have u14 := hasTouch.any home
  have u15 := hasChainSpaceR.any home
  have u16 := app99 u14 u15
  have u17 := app99 u0 u16
  have u18 := hasEmptyR.any home
  have u19 := app99 u14 u18
  have u20 := app99 u0 u19
  have u21 := hasInsertR.any home
  have u22 := app99 u1 u21
  have u23 := app99 u0 u22
  have u24 := hasCutR.any home
  have u25 := app99 u1 u24
  have u26 := app99 u0 u25
  have u27 := hasSelectR.any home
  have u28 := app99 u1 u27
  have u29 := app99 u0 u28
  have u30 := hasForgetR.any home
  have u31 := app99 u1 u30
  have u32 := app99 u0 u31
  have u33 := hasSeriesR.any home
  have u34 := app99 u0 u33
  have u35 := hasTabulateR.any home
  have u36 := app99 u0 u35
  have u37 := hasInspectR.any home
  have u38 := app99 u0 u37
  have u39 := hasNilG.any home
  have u40 := app99 u38 u39
  have u41 := app99 u36 u40
  have u42 := app99 u34 u41
  have u43 := app99 u32 u42
  have u44 := app99 u29 u43
  have u45 := app99 u26 u44
  have u46 := app99 u23 u45
  have u47 := app99 u20 u46
  have u48 := app99 u17 u47
  have u49 := app99 u13 u48
  have u50 := app99 u10 u49
  have u51 := app99 u7 u50
  have u52 := app99 u4 u51
  exact u52

set_option maxRecDepth 8192 in
theorem hasShapes : Knows.{9} (Fusion.shapes) 748 := by
  have u0 := hasConsG.any home
  have u1 := hasEmit.any home
  have u2 := hasSpace.any home
  have u3 := hasTEmpty.any home
  have u4 := app99 u2 u3
  have u5 := app99 u1 u4
  have u6 := app99 u0 u5
  have u7 := hasTUnit.any home
  have u8 := app99 u2 u7
  have u9 := app99 u1 u8
  have u10 := app99 u0 u9
  have u11 := hasUnitM.any home
  have u12 := app99 u1 u11
  have u13 := app99 u0 u12
  have u14 := hasCross.any home
  have u15 := hasAltR.any home
  have u16 := app99 u14 u15
  have u17 := app99 u0 u16
  have u18 := hasLeftR.any home
  have u19 := app99 u14 u18
  have u20 := app99 u0 u19
  have u21 := hasRightR.any home
  have u22 := app99 u14 u21
  have u23 := app99 u0 u22
  have u24 := hasTouch.any home
  have u25 := hasFour.any home
  let s1 := extend home Index
  let s2 := extend s1 Index
  let s3 := extend s2 Index
  let s4 := extend s3 Index
  have u26 := hasSpace.any s4
  have u27 := hasTree.any s4
  have u28 := variableHere home Index
  have u29 := u28.pull Index
  have u30 := u29.pull Index
  have u31 := u30.pull Index
  have u32 := app99 u27 u31
  have u33 := variableHere s1 Index
  have u34 := u33.pull Index
  have u35 := u34.pull Index
  have u36 := app99 u32 u35
  have u37 := variableHere s2 Index
  have u38 := u37.pull Index
  have u39 := app99 u36 u38
  have u40 := variableHere s3 Index
  have u41 := app99 u39 u40
  have u42 := app99 u26 u41
  have u43 := lam99 u42
  have u44 := lam99 u43
  have u45 := lam99 u44
  have u46 := lam99 u45
  have u47 := app99 u25 u46
  have u48 := app99 u24 u47
  have u49 := app99 u0 u48
  have u50 := hasLeaf.any home
  have u51 := app99 u25 u50
  have u52 := app99 u24 u51
  have u53 := app99 u0 u52
  have u54 := hasUnaryNode.any home
  have u55 := app99 u25 u54
  have u56 := app99 u24 u55
  have u57 := app99 u0 u56
  have u58 := hasFork.any home
  have u59 := app99 u25 u58
  have u60 := app99 u24 u59
  have u61 := app99 u0 u60
  have u62 := hasFan.any home
  have u63 := app99 u25 u62
  have u64 := app99 u24 u63
  have u65 := app99 u0 u64
  have u66 := hasNilG.any home
  have u67 := app99 u65 u66
  have u68 := app99 u61 u67
  have u69 := app99 u57 u68
  have u70 := app99 u53 u69
  have u71 := app99 u49 u70
  have u72 := app99 u23 u71
  have u73 := app99 u20 u72
  have u74 := app99 u17 u73
  have u75 := app99 u13 u74
  have u76 := app99 u10 u75
  have u77 := app99 u6 u76
  exact u77

set_option maxRecDepth 8192 in
theorem hasChainsKit : Knows.{9} (Fusion.chainsKit) 221 := by
  have u0 := hasConsG.any home
  have u1 := hasByType.any home
  have u2 := hasLen.any home
  have u3 := app99 u1 u2
  have u4 := app99 u0 u3
  have u5 := hasCat.any home
  have u6 := app99 u1 u5
  have u7 := app99 u0 u6
  have u8 := hasMem.any home
  have u9 := app99 u1 u8
  have u10 := app99 u0 u9
  have u11 := hasGet.any home
  have u12 := app99 u1 u11
  have u13 := app99 u0 u12
  have u14 := hasKeep.any home
  have u15 := app99 u1 u14
  have u16 := app99 u0 u15
  have u17 := hasByTwo.any home
  have u18 := hasMap.any home
  have u19 := app99 u17 u18
  have u20 := app99 u0 u19
  have u21 := hasFlat.any home
  have u22 := app99 u17 u21
  have u23 := app99 u0 u22
  have u24 := hasNilG.any home
  have u25 := app99 u23 u24
  have u26 := app99 u20 u25
  have u27 := app99 u16 u26
  have u28 := app99 u13 u27
  have u29 := app99 u10 u28
  have u30 := app99 u7 u29
  have u31 := app99 u4 u30
  exact u31
end
end Dovetail.Code

/- DovetailLiteralJobs -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem prependDevice {v : Message} {l : Fusion.Medium} {m k}
    (x : Knows.{9} v m) (h : Knows.{9} l k) :
    Knows.{9} (Fusion.emit v :: l) (15+m+k) := by
  have a := app99 (hasEmit.any home) (x.any home)
  have b := app99 (hasConsG.any home) a
  have q := app99 b (h.any home)
  exact q.budget (by omega)

theorem hasArithmeticR : Knows.{9} (Fusion.arithmetic) 243 :=
  prependDevice (castNum (List.mem_of_getElem? (i:=9) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=11) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=10) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=14) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=15) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=16) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=17) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=20) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (app99 hasSpace hasTBool) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=1) rfl)) <|
  hasNilG

theorem hasSamplesR : Knows.{9} (Fusion.pureSamples) 177 :=
  prependDevice (castSmall (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castSmall (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castNum (List.mem_of_getElem? (i:=21) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castType (List.mem_of_getElem? (i:=3) rfl)) <|
  hasNilG
end
end Dovetail.Code

/- DovetailDiagonal -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open Fusion.Dot

def reuse (t w : Message) := bySpace (fun A =>
  realize A A fun x =>
    evalAt A A (evalAt A (A → A) w x) x) t

theorem realizePoint {A B : Index} (f : A → B) (k : Message → Message)
    (h : ∀ a, k (point a) = point (f a)) : realize A B k = point f := by
  have p : ∃ g : A → B, ∀ a, point (g a) = k (point a) :=
    ⟨f,fun a => (h a).symm⟩
  unfold realize graph
  rw [dite_eq_left p]
  apply congrArg (@point (A → B))
  funext a
  have e : point (choose p a) = point (f a) := (choose_spec p a).trans (h a)
  exact (show ∀ x y : B, point x = point y → x = y from by intro x y u;cases u;rfl) _ _ e

theorem reuseEq (A : Index) (f : A → A → A) :
    reuse (space A) (point f) = point (fun x => f x x) := by
  rw [reuse,bySpace]
  apply realizePoint
  intro a
  simp only [evalAt,opened]

theorem hasReuse : Knows.{9} (reuse) 43 := by
  let s1 := extend home Message
  let s2 := extend s1 Message
  have u0 := hasUnspace.any s2
  let s3 := extend s2 Index
  have u1 := hasRealize.any s3
  have u2 := variableHere s2 Index
  have u3 := app99 u1 u2
  have u4 := app99 u3 u2
  let s4 := extend s3 Message
  have u5 := hasApplyTm.any s4
  have u6 := u2.pull Message
  have u7 := app99 u5 u6
  have u8 := app99 u7 u6
  have u9 := hasArrow.any s4
  have u10 := app99 u9 u6
  have u11 := app99 u10 u6
  have u12 := app99 u7 u11
  have u13 := variableHere s1 Message
  have u14 := u13.pull Index
  have u15 := u14.pull Message
  have u16 := app99 u12 u15
  have u17 := variableHere s3 Message
  have u18 := app99 u16 u17
  have u19 := app99 u8 u18
  have u20 := app99 u19 u17
  have u21 := lam99 u20
  have u22 := app99 u4 u21
  have u23 := lam99 u22
  have u24 := app99 u0 u23
  have u25 := variableHere home Message
  have u26 := u25.pull Message
  have u27 := app99 u24 u26
  have u28 := lam99 u27
  have u29 := lam99 u28
  exact u29

theorem canReuse {A : Index} {f : A → A → A} (h : Knows.{9} (space A) 1)
    (q : Knows.{9} (point f) 1) : Knows.{9} (point (fun x => f x x)) 47 := by
  rw [← reuseEq]
  exact app99 (app99 hasReuse h) q
end
end Dovetail.Code

/- DovetailLower -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasLocal0 : Knows.{9} (Fusion.layer.{0}) 223 :=
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=0) rfl)) (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=0) rfl))) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  prependDevice (castBand (l:=localMaps.{0} port1) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=0) rfl)) <|
  hasNilG

theorem hasNext0 : Knows.{9} (Fusion.climb.{0}) 65 :=
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{0} port1 port2) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=1) rfl)) <|
  hasNilG

theorem hasMove00 : Knows.{9} (Fusion.exchange.{0,0}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,0} port1 port1) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=2) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,0} port1 port1) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=2) rfl)) <|
  hasNilG

theorem hasMove01 : Knows.{9} (Fusion.exchange.{0,1}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,1} port1 port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=5) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,1} port1 port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=5) rfl)) <|
  hasNilG

theorem hasMove02 : Knows.{9} (Fusion.exchange.{0,2}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,2} port1 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=9) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,2} port1 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=9) rfl)) <|
  hasNilG

theorem hasMove03 : Knows.{9} (Fusion.exchange.{0,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,3} port1 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=14) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,3} port1 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=14) rfl)) <|
  hasNilG

theorem hasMove04 : Knows.{9} (Fusion.exchange.{0,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,4} port1 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=20) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,4} port1 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=20) rfl)) <|
  hasNilG

theorem hasMove05 : Knows.{9} (Fusion.exchange.{0,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,5} port1 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=27) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,5} port1 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=27) rfl)) <|
  hasNilG

theorem hasMove06 : Knows.{9} (Fusion.exchange.{0,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,6} port1 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=35) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,6} port1 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=35) rfl)) <|
  hasNilG

theorem hasMove07 : Knows.{9} (Fusion.exchange.{0,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{0,7} port1 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=43) rfl)) <|
  prependDevice (castBand (l:=upMaps.{0,7} port1 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=43) rfl)) <|
  hasNilG

theorem hasLocal1 : Knows.{9} (Fusion.layer.{1}) 223 :=
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=3) rfl)) (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=3) rfl))) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  prependDevice (castBand (l:=localMaps.{1} port2) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=3) rfl)) <|
  hasNilG

theorem hasNext1 : Knows.{9} (Fusion.climb.{1}) 65 :=
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{1} port2 port3) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=4) rfl)) <|
  hasNilG

theorem hasMove11 : Knows.{9} (Fusion.exchange.{1,1}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,1} port2 port2) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=6) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,1} port2 port2) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=6) rfl)) <|
  hasNilG

theorem hasMove12 : Knows.{9} (Fusion.exchange.{1,2}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,2} port2 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=10) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,2} port2 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=10) rfl)) <|
  hasNilG

theorem hasMove13 : Knows.{9} (Fusion.exchange.{1,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,3} port2 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=15) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,3} port2 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=15) rfl)) <|
  hasNilG

theorem hasMove14 : Knows.{9} (Fusion.exchange.{1,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,4} port2 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=21) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,4} port2 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=21) rfl)) <|
  hasNilG

theorem hasMove15 : Knows.{9} (Fusion.exchange.{1,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,5} port2 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=28) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,5} port2 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=28) rfl)) <|
  hasNilG

theorem hasMove16 : Knows.{9} (Fusion.exchange.{1,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,6} port2 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=36) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,6} port2 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=36) rfl)) <|
  hasNilG

theorem hasMove17 : Knows.{9} (Fusion.exchange.{1,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{1,7} port2 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=44) rfl)) <|
  prependDevice (castBand (l:=upMaps.{1,7} port2 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=44) rfl)) <|
  hasNilG
end
end Dovetail.Code

/- DovetailMiddle -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasLocal2 : Knows.{9} (Fusion.layer.{2}) 223 :=
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=7) rfl)) (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=7) rfl))) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  prependDevice (castBand (l:=localMaps.{2} port3) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=7) rfl)) <|
  hasNilG

theorem hasNext2 : Knows.{9} (Fusion.climb.{2}) 65 :=
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{2} port3 port4) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=8) rfl)) <|
  hasNilG

theorem hasMove22 : Knows.{9} (Fusion.exchange.{2,2}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,2} port3 port3) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=11) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,2} port3 port3) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=11) rfl)) <|
  hasNilG

theorem hasMove23 : Knows.{9} (Fusion.exchange.{2,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,3} port3 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=16) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,3} port3 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=16) rfl)) <|
  hasNilG

theorem hasMove24 : Knows.{9} (Fusion.exchange.{2,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,4} port3 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=22) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,4} port3 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=22) rfl)) <|
  hasNilG

theorem hasMove25 : Knows.{9} (Fusion.exchange.{2,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,5} port3 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=29) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,5} port3 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=29) rfl)) <|
  hasNilG

theorem hasMove26 : Knows.{9} (Fusion.exchange.{2,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,6} port3 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=37) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,6} port3 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=37) rfl)) <|
  hasNilG

theorem hasMove27 : Knows.{9} (Fusion.exchange.{2,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{2,7} port3 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=45) rfl)) <|
  prependDevice (castBand (l:=upMaps.{2,7} port3 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=45) rfl)) <|
  hasNilG

theorem hasLocal3 : Knows.{9} (Fusion.layer.{3}) 223 :=
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=12) rfl)) (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=12) rfl))) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  prependDevice (castBand (l:=localMaps.{3} port4) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=12) rfl)) <|
  hasNilG

theorem hasNext3 : Knows.{9} (Fusion.climb.{3}) 65 :=
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{3} port4 port5) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=13) rfl)) <|
  hasNilG

theorem hasMove33 : Knows.{9} (Fusion.exchange.{3,3}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,3} port4 port4) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=17) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,3} port4 port4) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=17) rfl)) <|
  hasNilG

theorem hasMove34 : Knows.{9} (Fusion.exchange.{3,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,4} port4 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=23) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,4} port4 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=23) rfl)) <|
  hasNilG

theorem hasMove35 : Knows.{9} (Fusion.exchange.{3,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,5} port4 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=30) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,5} port4 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=30) rfl)) <|
  hasNilG

theorem hasMove36 : Knows.{9} (Fusion.exchange.{3,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,6} port4 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=38) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,6} port4 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=38) rfl)) <|
  hasNilG

theorem hasMove37 : Knows.{9} (Fusion.exchange.{3,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{3,7} port4 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=46) rfl)) <|
  prependDevice (castBand (l:=upMaps.{3,7} port4 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=46) rfl)) <|
  hasNilG

theorem hasLocal4 : Knows.{9} (Fusion.layer.{4}) 223 :=
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=18) rfl)) (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=18) rfl))) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  prependDevice (castBand (l:=localMaps.{4} port5) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=18) rfl)) <|
  hasNilG

theorem hasNext4 : Knows.{9} (Fusion.climb.{4}) 65 :=
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{4} port5 port6) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=19) rfl)) <|
  hasNilG

theorem hasMove44 : Knows.{9} (Fusion.exchange.{4,4}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,4} port5 port5) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=24) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,4} port5 port5) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=24) rfl)) <|
  hasNilG

theorem hasMove45 : Knows.{9} (Fusion.exchange.{4,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,5} port5 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=31) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,5} port5 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=31) rfl)) <|
  hasNilG

theorem hasMove46 : Knows.{9} (Fusion.exchange.{4,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,6} port5 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=39) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,6} port5 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=39) rfl)) <|
  hasNilG

theorem hasMove47 : Knows.{9} (Fusion.exchange.{4,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{4,7} port5 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=47) rfl)) <|
  prependDevice (castBand (l:=upMaps.{4,7} port5 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=47) rfl)) <|
  hasNilG
end
end Dovetail.Code

/- DovetailUpper -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasLocal5 : Knows.{9} (Fusion.layer.{5}) 223 :=
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=25) rfl)) (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=25) rfl))) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  prependDevice (castBand (l:=localMaps.{5} port6) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=25) rfl)) <|
  hasNilG

theorem hasNext5 : Knows.{9} (Fusion.climb.{5}) 65 :=
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{5} port6 port7) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=26) rfl)) <|
  hasNilG

theorem hasMove55 : Knows.{9} (Fusion.exchange.{5,5}) 33 :=
  prependDevice (castBand (l:=upMaps.{5,5} port6 port6) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=32) rfl)) <|
  prependDevice (castBand (l:=upMaps.{5,5} port6 port6) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=32) rfl)) <|
  hasNilG

theorem hasMove56 : Knows.{9} (Fusion.exchange.{5,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{5,6} port6 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=40) rfl)) <|
  prependDevice (castBand (l:=upMaps.{5,6} port6 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=40) rfl)) <|
  hasNilG

theorem hasMove57 : Knows.{9} (Fusion.exchange.{5,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{5,7} port6 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=48) rfl)) <|
  prependDevice (castBand (l:=upMaps.{5,7} port6 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=48) rfl)) <|
  hasNilG

theorem hasLocal6 : Knows.{9} (Fusion.layer.{6}) 223 :=
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=33) rfl)) (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=33) rfl))) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  prependDevice (castBand (l:=localMaps.{6} port7) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=33) rfl)) <|
  hasNilG

theorem hasNext6 : Knows.{9} (Fusion.climb.{6}) 65 :=
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  prependDevice (castBand (l:=nextMaps.{6} port7 port8) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=34) rfl)) <|
  hasNilG

theorem hasMove66 : Knows.{9} (Fusion.exchange.{6,6}) 33 :=
  prependDevice (castBand (l:=upMaps.{6,6} port7 port7) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=41) rfl)) <|
  prependDevice (castBand (l:=upMaps.{6,6} port7 port7) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=41) rfl)) <|
  hasNilG

theorem hasMove67 : Knows.{9} (Fusion.exchange.{6,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{6,7} port7 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=49) rfl)) <|
  prependDevice (castBand (l:=upMaps.{6,7} port7 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=49) rfl)) <|
  hasNilG

theorem hasLocal7 : Knows.{9} (Fusion.layer.{7}) 223 :=
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=2) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=5) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=7) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=3) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=8) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (canReuse (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=42) rfl)) (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=9) rfl) (List.mem_of_getElem? (i:=42) rfl))) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=10) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=11) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  prependDevice (castBand (l:=localMaps.{7} port8) (List.mem_of_getElem? (i:=12) rfl) (List.mem_of_getElem? (i:=42) rfl)) <|
  hasNilG

theorem hasMove77 : Knows.{9} (Fusion.exchange.{7,7}) 33 :=
  prependDevice (castBand (l:=upMaps.{7,7} port8 port8) (List.mem_of_getElem? (i:=0) rfl) (List.mem_of_getElem? (i:=50) rfl)) <|
  prependDevice (castBand (l:=upMaps.{7,7} port8 port8) (List.mem_of_getElem? (i:=1) rfl) (List.mem_of_getElem? (i:=50) rfl)) <|
  hasNilG
end
end Dovetail.Code

/- DovetailWiring -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem merge {l r : Fusion.Medium} {s t} (a : Knows.{9} l s) (b : Knows.{9} r t) :
    Knows.{9} (l ++ r) (1+s+1+t+1) := by
  have w := atom.{9} (a:=@List.append Fusion.Reaction) (singleOp (fits Fusion.Reaction)
    (List.mem_of_getElem? (i:=2) rfl))
  exact app99 (app99 w a) b

set_option maxRecDepth 8192 in
theorem hasBandList : Knows.{9} Fusion.strata.flatten 3581 :=
  merge hasLocal0 <|
  merge hasNext0 <|
  merge hasMove00 <|
  merge hasMove01 <|
  merge hasMove02 <|
  merge hasMove03 <|
  merge hasMove04 <|
  merge hasMove05 <|
  merge hasMove06 <|
  merge hasMove07 <|
  merge hasLocal1 <|
  merge hasNext1 <|
  merge hasMove11 <|
  merge hasMove12 <|
  merge hasMove13 <|
  merge hasMove14 <|
  merge hasMove15 <|
  merge hasMove16 <|
  merge hasMove17 <|
  merge hasLocal2 <|
  merge hasNext2 <|
  merge hasMove22 <|
  merge hasMove23 <|
  merge hasMove24 <|
  merge hasMove25 <|
  merge hasMove26 <|
  merge hasMove27 <|
  merge hasLocal3 <|
  merge hasNext3 <|
  merge hasMove33 <|
  merge hasMove34 <|
  merge hasMove35 <|
  merge hasMove36 <|
  merge hasMove37 <|
  merge hasLocal4 <|
  merge hasNext4 <|
  merge hasMove44 <|
  merge hasMove45 <|
  merge hasMove46 <|
  merge hasMove47 <|
  merge hasLocal5 <|
  merge hasNext5 <|
  merge hasMove55 <|
  merge hasMove56 <|
  merge hasMove57 <|
  merge hasLocal6 <|
  merge hasNext6 <|
  merge hasMove66 <|
  merge hasMove67 <|
  merge hasLocal7 <|
  merge hasMove77 <|
  hasNilG

theorem hasCycleOnly : Knows.{9} ([Fusion.cycle]) 57 := by
  have u0 := hasConsG.any home
  have u1 := hasCycleR.any home
  have u2 := app99 u0 u1
  have u3 := hasNilG.any home
  have u4 := app99 u2 u3
  exact u4

theorem hasMedium : Knows.{9} Fusion.medium 6161 := by
  unfold Fusion.medium Fusion.recipes
  rw [List.flatten_append]
  exact merge (merge hasBasic <| merge hasStructures <| merge hasShapes <| merge hasCycleOnly <| merge hasChainsKit <| merge hasArithmeticR <| merge hasSamplesR <| hasNilG) hasBandList
end
end Dovetail.Code

/- DovetailDynamics -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasPulseR : Knows.{9} (Fusion.pulse) 33 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 (List ((List Message) → Message))
  have u0 := hasAppendF.any s2
  have u1 := variableHere s1 (List ((List Message) → Message))
  have u2 := app99 u0 u1
  have u3 := hasEachF.any s2
  let s3 := extend s2 ((List Message) → Message)
  have u4 := hasEachF.any s3
  let s4 := extend s3 ((List Message) → Message)
  have u5 := hasMapGF.any s4
  have u6 := variableHere s4 (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)
  have u7 := variableHere s2 ((List Message) → Message)
  have u8 := u7.pull ((List Message) → Message)
  have u9 := u8.pull (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)
  have u10 := app99 u6 u9
  have u11 := variableHere s3 ((List Message) → Message)
  have u12 := u11.pull (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message)
  have u13 := app99 u10 u12
  have u14 := lam99 u13
  have u15 := app99 u5 u14
  have u16 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u17 := u16.pull (List ((List Message) → Message))
  have u18 := u17.pull ((List Message) → Message)
  have u19 := u18.pull ((List Message) → Message)
  have u20 := app99 u15 u19
  have u21 := lam99 u20
  have u22 := app99 u4 u21
  have u23 := u1.pull ((List Message) → Message)
  have u24 := app99 u22 u23
  have u25 := lam99 u24
  have u26 := app99 u3 u25
  have u27 := app99 u26 u1
  have u28 := app99 u2 u27
  have u29 := lam99 u28
  have u30 := lam99 u29
  exact u30

theorem hasCloudR : Knows.{9} (Fusion.cloud) 111 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 (Nat → Nat)
  let s3 := extend s2 (Nat → Nat)
  have u0 := hasLoopPool.any s3
  have u1 := hasConsF.any s3
  have u2 := hasOneP.any s3
  have u3 := hasCountFn.any s3
  have u4 := variableHere s1 (Nat → Nat)
  have u5 := u4.pull (Nat → Nat)
  have u6 := app09 u3 u5
  have u7 := app99 u2 u6
  have u8 := app99 u1 u7
  have u9 := variableHere s2 (Nat → Nat)
  have u10 := app09 u3 u9
  have u11 := app99 u2 u10
  have u12 := app99 u1 u11
  have u13 := hasNilF.any s3
  have u14 := app99 u12 u13
  have u15 := app99 u8 u14
  have u16 := app99 u0 u15
  let s4 := extend s3 Nat
  let s5 := extend s4 (List ((List Message) → Message))
  have u17 := hasPulseR.any s5
  have u18 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u19 := u18.pull (Nat → Nat)
  have u20 := u19.pull (Nat → Nat)
  have u21 := u20.pull Nat
  have u22 := u21.pull (List ((List Message) → Message))
  have u23 := app99 u17 u22
  have u24 := variableHere s4 (List ((List Message) → Message))
  have u25 := app99 u23 u24
  have u26 := lam99 u25
  have u27 := lam09 u26
  have u28 := app99 u16 u27
  have u29 := lam09 u28
  have u30 := lam09 u29
  have u31 := lam99 u30
  refine Has.same u31 ?_
  intro _
  funext d u v n
  induction n with
  | zero => rfl
  | succ n ih => rw [Fusion.cloud,loop,ih]

theorem amountEq (a : Fusion.Particle) (i : Nat) :
    select (fun f : Nat → Nat => Fusion.fixed f = a []) (fun _ => 0) i = Fusion.amount a i := by
  by_cases p : ∃ f, Fusion.fixed f = a []
  · rw [Fusion.amount,select,dite_eq_left p,dite_eq_left p]
  · rw [Fusion.amount,select,dite_eq_right p,dite_eq_right p]

theorem hasAmountR : Knows.{9} (Fusion.amount) 40 := by
  let s1 := extend home ((List Message) → Message)
  let s2 := extend s1 Nat
  have u0 := hasChooseR.any s2
  let s3 := extend s2 (Nat → Nat)
  have u1 := hasEqD.any s3
  have u2 := hasCountFn.any s3
  have u3 := variableHere s2 (Nat → Nat)
  have u4 := app09 u2 u3
  have u5 := app99 u1 u4
  have u6 := variableHere home ((List Message) → Message)
  have u7 := u6.pull Nat
  have u8 := u7.pull (Nat → Nat)
  have u9 := hasNilD.any s3
  have u10 := app99 u8 u9
  have u11 := app90 u5 u10
  have u12 := lam00 u11
  have u13 := app00 u0 u12
  let s4 := extend s2 Nat
  have u14 := hasZero.any s4
  have u15 := lam00 u14
  have u16 := app00 u13 u15
  have u17 := variableHere s1 Nat
  have u18 := app00 u16 u17
  have u19 := lam00 u18
  have u20 := lam90 u19
  refine Has.same u20 ?_
  intro _
  funext a i
  exact amountEq a i

theorem hasYieldR : Knows.{9} (Fusion.yieldAt) 55 := by
  let s1 := extend home (List ((List Message) → Message))
  let s2 := extend s1 Nat
  have u0 := hasSum.any s2
  have u1 := hasMapFN.any s2
  let s3 := extend s2 ((List Message) → Message)
  have u2 := hasAmountR.any s3
  have u3 := variableHere s2 ((List Message) → Message)
  have u4 := app90 u2 u3
  have u5 := variableHere s1 Nat
  have u6 := u5.pull ((List Message) → Message)
  have u7 := app00 u4 u6
  have u8 := lam90 u7
  have u9 := app99 u1 u8
  have u10 := variableHere home (List ((List Message) → Message))
  have u11 := u10.pull Nat
  have u12 := app90 u9 u11
  have u13 := app00 u0 u12
  have u14 := lam00 u13
  have u15 := lam90 u14
  exact u15

theorem hasJointR : Knows.{9} (Fusion.joint) 197 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 (Nat → Nat)
  let s3 := extend s2 (Nat → Nat)
  let s4 := extend s3 Nat
  have u0 := hasPow.any s4
  have u1 := hasTwo.any s4
  have u2 := app00 u0 u1
  have u3 := hasAdd.any s4
  have u4 := hasInc.any s4
  have u5 := variableHere s3 Nat
  have u6 := app00 u4 u5
  have u7 := app00 u3 u6
  have u8 := hasYieldR.any s4
  have u9 := hasCloudR.any s4
  have u10 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u11 := u10.pull (Nat → Nat)
  have u12 := u11.pull (Nat → Nat)
  have u13 := u12.pull Nat
  have u14 := app99 u9 u13
  have u15 := variableHere s1 (Nat → Nat)
  have u16 := u15.pull (Nat → Nat)
  have u17 := u16.pull Nat
  have u18 := app09 u14 u17
  have u19 := variableHere s2 (Nat → Nat)
  have u20 := u19.pull Nat
  have u21 := app09 u18 u20
  have u22 := app09 u21 u5
  have u23 := app90 u8 u22
  have u24 := app00 u23 u5
  have u25 := app00 u7 u24
  have u26 := app00 u2 u25
  have u27 := lam00 u26
  have u28 := lam00 u27
  have u29 := lam00 u28
  have u30 := lam90 u29
  exact u30

theorem hasCollectR : Knows.{0} (Fusion.collect) 24 := by
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Nat → Nat)
  let s3 := extend s2 Nat
  have u0 := hasSum.any s3
  have u1 := hasMapNN.any s3
  have u2 := variableHere s1 (Nat → Nat → Nat)
  have u3 := u2.pull Nat
  have u4 := u3.pull Nat
  have u5 := variableHere s3 Nat
  have u6 := app00 u4 u5
  have u7 := variableHere s2 Nat
  have u8 := u7.pull Nat
  have u9 := app00 u6 u8
  have u10 := lam00 u9
  have u11 := app00 u1 u10
  have u12 := hasRange.any s3
  have u13 := hasInc.any s3
  have u14 := variableHere home Nat
  have u15 := u14.pull (Nat → Nat → Nat)
  have u16 := u15.pull Nat
  have u17 := app00 u13 u16
  have u18 := app00 u12 u17
  have u19 := app00 u11 u18
  have u20 := app00 u0 u19
  have u21 := lam00 u20
  have u22 := lam00 u21
  have u23 := lam00 u22
  exact u23
end
end Dovetail.Code

/- DovetailPopulation -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

def fromTable (d : Fusion.Medium) (k : Nat) (t : Nat → Fusion.Rate) :=
  Fusion.collect k fun i => Fusion.joint d (t i) (t (k-i))

theorem sameTable (d : Fusion.Medium) (j) :
    earlier Nat.succ (fromTable d) j = Fusion.population d j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => rw [Fusion.population,earlier]
    | succ k =>
      rw [Fusion.population,earlier]
      funext n
      rw [fromTable,Fusion.collect,Fusion.collect]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i e
      have h := Nat.le_of_lt_succ (List.mem_range.mp e)
      have l := Nat.sub_le k i
      simp only [dite_eq_left h,dite_eq_left l,ih i (Nat.lt_succ_of_le h),
        ih (k-i) (Nat.lt_succ_of_le l)]

theorem hasFromTable : Knows.{9} (fromTable) 250 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 Nat
  let s3 := extend s2 (Nat → Nat → Nat)
  have u0 := hasCollectR.any s3
  have u1 := variableHere s1 Nat
  have u2 := u1.pull (Nat → Nat → Nat)
  have u3 := app00 u0 u2
  let s4 := extend s3 Nat
  have u4 := hasJointR.any s4
  have u5 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u6 := u5.pull Nat
  have u7 := u6.pull (Nat → Nat → Nat)
  have u8 := u7.pull Nat
  have u9 := app90 u4 u8
  have u10 := variableHere s2 (Nat → Nat → Nat)
  have u11 := u10.pull Nat
  have u12 := variableHere s3 Nat
  have u13 := app00 u11 u12
  have u14 := app00 u9 u13
  have u15 := hasSub.any s4
  have u16 := u2.pull Nat
  have u17 := app00 u15 u16
  have u18 := app00 u17 u12
  have u19 := app00 u11 u18
  have u20 := app00 u14 u19
  have u21 := lam00 u20
  have u22 := app00 u3 u21
  have u23 := lam00 u22
  have u24 := lam00 u23
  have u25 := lam90 u24
  exact u25

theorem hasPopulation : Knows.{9} (Fusion.population) 257 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u0 := hasEarlierR.any s1
  have u1 := hasInc.any s1
  have u2 := app00 u0 u1
  have u3 := hasFromTable.any s1
  have u4 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u5 := app90 u3 u4
  have u6 := app00 u2 u5
  have u7 := lam90 u6
  refine Has.same u7 ?_
  intro _
  funext d j
  exact sameTable d j

theorem hasPatterns : Knows.{9} (Fusion.patterns) 14 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u0 := hasPow.any s1
  have u1 := hasTwo.any s1
  have u2 := app00 u0 u1
  have u3 := hasMul.any s1
  have u4 := hasLengthG.any s1
  have u5 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u6 := app90 u4 u5
  have u7 := app00 u3 u6
  have u8 := app00 u7 u6
  have u9 := app00 u2 u8
  have u10 := lam90 u9
  exact u10

theorem hasRunAt : Knows.{9} (Fusion.runAt) 266 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  let s2 := extend s1 Nat
  have u0 := hasPopulation.any s2
  have u1 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u2 := u1.pull Nat
  have u3 := app90 u0 u2
  have u4 := variableHere s1 Nat
  have u5 := app00 u3 u4
  have u6 := app00 u5 u4
  have u7 := lam00 u6
  have u8 := lam90 u7
  exact u8

theorem hasVolume : Knows.{9} (Fusion.volume) 555 := by
  let s1 := extend home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u0 := hasRunAt.any s1
  have u1 := variableHere home (List (((List Message) → Message) → ((List Message) → Message) → (List Message) → Message))
  have u2 := app90 u0 u1
  have u3 := hasPatterns.any s1
  have u4 := app90 u3 u1
  have u5 := app00 u2 u4
  have u6 := app00 u2 u5
  have u7 := lam90 u6
  exact u7

theorem hasR105 : Knows.{0} (TreeColors.hundredFifthEntry) 6717 := by
  have u0 := hasVolume.any home
  have u1 := hasMedium.any home
  have u2 := app90 u0 u1
  exact u2

theorem hasMass : Knows.{0} (Fusion.population Fusion.medium) 6419 := by
  have u0 := hasPopulation.any home
  have u1 := hasMedium.any home
  have u2 := app90 u0 u1
  exact u2
end
end Dovetail.Code

/- DovetailFair -/
namespace Dovetail

theorem fair (r : Nat) :
    round r = (roster r).map fun p => (p,run p (r-p.cost)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [round,ih,roster,List.map_append,List.map_append,List.map_map,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro p hp
      have a := (memRoster.mp hp).2
      rw [show r+1-p.cost = r-p.cost+1 by omega]
      rfl
    · apply List.map_congr_left
      intro p hp
      have a := (memBatch.mp hp).2
      rw [show r+1-p.cost = 1 by omega]
      rfl

theorem observations (r : Nat) :
    flags r = (roster r).map (fun p => (run p (r-p.cost)).isNone) := by
  rw [flags,fair,List.map_map]
  rfl

theorem fixedIndex {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    (roster r).idxOf p = address p := by
  induction c with
  | refl => rfl
  | @step s c ih => rw [roster,List.idxOf_append,ite_eq_left (memRoster.mpr ⟨h,c⟩),ih]

theorem seat {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    address p < (roster r).length := by
  rw [← fixedIndex h c]
  exact List.idxOf_lt_length_of_mem (memRoster.mpr ⟨h,c⟩)

theorem observed {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    (flags r)[address p]? = some (run p (r-p.cost)).isNone := by
  have e : p ∈ roster r := memRoster.mpr ⟨h,c⟩
  have l := List.idxOf_lt_length_of_mem e
  rw [observations,← fixedIndex h c,List.getElem?_map,List.getElem?_eq_getElem l,
    List.getElem_idxOf l]
  rfl

theorem addresses {p q : Job} (u : p.valid) (v : q.valid)
    (e : address p = address q) : p = q := by
  let n := max p.cost q.cost + 1
  have a : p.cost < n := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have b : q.cost < n := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  rw [← fixedIndex u a,← fixedIndex v b] at e
  have hf := List.getElem_idxOf (List.idxOf_lt_length_of_mem
    (memRoster.mpr ⟨u,a⟩))
  have hg := List.getElem_idxOf (List.idxOf_lt_length_of_mem
    (memRoster.mpr ⟨v,b⟩))
  have eq := congrArg (fun i => (roster n)[i]?) e
  simp only [List.getElem?_eq_getElem
    (List.idxOf_lt_length_of_mem (memRoster.mpr ⟨u,a⟩)),
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (memRoster.mpr ⟨v,b⟩)),
    hf,hg,Option.some.injEq] at eq
  exact eq
end Dovetail

/- DovetailRead -/
namespace Dovetail

theorem bitOfPack {bs : List Bool} {i : Nat} {b : Bool} (v : bs[i]? = some b) :
    (pack bs).testBit i = b := by
  induction bs generalizing i with
  | nil => simp at v
  | cons a t ih =>
    cases i with
    | zero =>
      have e : a = b := Option.some.inj v
      rw [pack,Nat.testBit_zero,e]
      cases b <;> simp [Nat.add_mod]
    | succ i =>
      rw [pack,Nat.testBit_succ,show (2 * pack t + a.toNat)/2 = pack t by
        have h := a.toNat_le
        omega]
      exact ih v

theorem packBound (bs : List Bool) : pack bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons a l ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    have h := a.toNat_le
    omega

theorem bitAt {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    (output r).testBit (address p) = (run p (r-p.cost)).isNone := by
  cases r with
  | zero => omega
  | succ r =>
    have u : address p < (flags (r+1)).length := by
      rw [observations,List.length_map]
      exact seat h c
    apply bitOfPack
    rw [trace,List.getElem?_append_left u]
    exact observed h c

theorem history {j r : Nat} (e : j ≤ r) :
    ∃ tail, trace r = tail ++ trace j := by
  induction e with
  | refl => exact ⟨[],rfl⟩
  | @step i _ ih =>
    obtain ⟨l,w⟩ := ih
    exact ⟨flags (i+1) ++ l,by rw [trace,w,List.append_assoc]⟩

/-- One integer records every intermediate observation, including
those made before a later halt. -/
theorem previousBit {p : Job} (h : p.valid) {j r} (c : p.cost < j) (e : j ≤ r) :
    (output r).testBit ((trace r).length - (trace j).length + address p) =
      (run p (j-p.cost)).isNone := by
  obtain ⟨l,w⟩ := history e
  apply bitOfPack
  rw [w,List.length_append,Nat.add_sub_cancel,List.getElem?_append_right
    (Nat.le_add_right l.length _),Nat.add_sub_cancel_left]
  cases j with
  | zero => omega
  | succ j =>
    have u : address p < (flags (j+1)).length := by
      rw [observations,List.length_map]
      exact seat h c
    rw [trace,List.getElem?_append_left u]
    exact observed h c

theorem highBit (t : Nat) :
    ∃ l, trace (t+1) = l ++ [true] := by
  induction t with
  | zero => exact ⟨[],rfl⟩
  | succ t ih =>
    obtain ⟨l,w⟩ := ih
    exact ⟨flags (t+2) ++ l,by rw [trace,w,List.append_assoc]⟩

theorem bitLength (t : Nat) :
    2^((trace (t+1)).length-1) ≤ output (t+1) ∧
    output (t+1) < 2^(trace (t+1)).length := by
  refine ⟨?_,packBound _⟩
  apply Nat.le_of_not_gt
  intro h
  have z := Nat.testBit_lt_two_pow h
  have b : (output (t+1)).testBit ((trace (t+1)).length-1) = true := by
    apply bitOfPack
    obtain ⟨l,w⟩ := highBit t
    rw [w,List.length_append,List.length_singleton,Nat.add_sub_cancel,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  exact Bool.noConfusion (z.symm.trans b)
end Dovetail

/- DovetailFinal -/
namespace Dovetail
open Classical

theorem still {p : Job} {s t} (h : run p s = none) (a : s ≤ t) :
    run p t = none := by
  induction a with
  | refl => exact h
  | step _ ih => rw [run,ih];rfl

theorem earliest {p : Job} {r} (e : run p r = none) :
    run p (rewind p r) = none ∧ ∀ j, run p j = none → rewind p r ≤ j := by
  induction r with
  | zero => exact ⟨e,fun j _ => Nat.zero_le j⟩
  | succ t ih =>
    rw [rewind]
    split
    next h => exact ih (Option.isNone_iff_eq_none.mp h)
    next h =>
      refine ⟨e,fun j a => Nat.lt_of_not_ge fun l => h ?_⟩
      rw [still a l]
      rfl

theorem delay_spec {p : Job} (s : Stops p) :
    run p (delay p) = none ∧ ∀ j, run p j = none → delay p ≤ j := by
  rw [delay,dite_eq_left s]
  exact earliest (choose_spec s)

theorem latest_le {ps : List Job} {r} :
    latest ps ≤ r ↔ ∀ p ∈ ps, p.cost + delay p ≤ r := by
  induction ps with
  | nil => simp [latest]
  | cons x xs ih => simp only [latest,Nat.max_le,ih,List.forall_mem_cons]

def Final (w r : Nat) : Prop :=
  w ≤ r ∧ ∀ p : Job, p.valid → p.cost < w → Stops p → run p (r-p.cost) = none

/-- The prescribed round is exactly the earliest one at which the
protected prefix has all been admitted and will never change again. -/
theorem cutoff {w r} : finish w ≤ r ↔ Final w r := by
  rw [finish,Nat.max_le,latest_le]
  constructor
  · rintro ⟨l,z⟩
    refine ⟨l,fun p h c s => still (delay_spec s).1 ?_⟩
    have a := z p (memRoster.mpr ⟨h,c⟩)
    omega
  · rintro ⟨l,z⟩
    refine ⟨l,fun p hp => ?_⟩
    obtain ⟨h,c⟩ := memRoster.mp hp
    by_cases s : Stops p
    · have a := (delay_spec s).2 _ (z p h c s)
      omega
    · rw [delay,dite_eq_right s]
      omega

theorem width_le (w : Nat) : w ≤ finish w := Nat.le_max_left _ _

theorem solves {p : Job} (h : p.valid) {w} (c : p.cost < w) {r} (l : finish w ≤ r) :
    (output r).testBit (address p) = true ↔ Stops p := by
  have z := cutoff.mp l
  rw [bitAt h (Nat.lt_of_lt_of_le c z.1),Option.isNone_iff_eq_none]
  exact ⟨fun e => ⟨_,e⟩,z.2 p h c⟩

theorem settles {p : Job} (h : p.valid) {w} (c : p.cost < w) :
    (record w).testBit (address p) = true ↔ Stops p :=
  solves h c (Nat.le_refl _)

theorem notSooner {w r} (a : w ≤ r) (b : r < finish w) :
    ∃ p : Job, p.valid ∧ p.cost < w ∧ (output r).testBit (address p) = false ∧
      (record w).testBit (address p) = true := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le.mpr b
  refine cutoff.mpr ⟨a,fun p h c s => ?_⟩
  have e := bitAt h (Nat.lt_of_lt_of_le c a)
  by_cases z : run p (r-p.cost) = none
  · exact z
  · exact False.elim (no ⟨p,h,c,e.trans (by cases f : run p (r-p.cost) with
      | none => exact False.elim (z f)
      | some _ => rfl), (settles h c).mpr s⟩)
end Dovetail

/- DovetailDistinct -/
namespace Dovetail

private theorem maps {α β : Type} {l : List α} {f : α → β} (n : l.Nodup)
    (h : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (n.imp fun e p => e (h _ _ p))

private theorem chunks {α β : Type} {l : List α} {f : α → List β} (n : l.Nodup)
    (d : ∀ i, (f i).Nodup)
    (sep : ∀ i j x, x ∈ f i → x ∈ f j → i = j) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨w,u⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨d a,ih u,?_⟩
    rintro x hx y hy rfl
    obtain ⟨b,h,l⟩ := List.mem_flatMap.mp hy
    exact w ((sep a b _ hx l).symm ▸ h)

private theorem uniquePairs {α β : Type} {l : List α} {r : List β} (a : l.Nodup)
    (b : r.Nodup) : (pairs l r).Nodup := by
  apply chunks a (fun x => maps b (by simp))
  intro i j x u v
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  obtain ⟨_,_,w⟩ := List.mem_map.mp v
  exact (Prod.mk.inj w).1.symm

private theorem uniqueWords {α : Type} {l : List α} (a : l.Nodup) (n) :
    (words l n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply chunks a (fun _ => maps ih (by simp))
    intro i j x u v
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,w⟩ := List.mem_map.mp v
    exact (List.cons.inj w).1.symm

private theorem bitUnique : bits.Nodup := by decide

theorem actionsUnique (q) : (actions q).Nodup := by
  rw [actions,List.nodup_cons]
  refine ⟨by simp,?_⟩
  apply chunks List.nodup_range (fun t => maps (uniquePairs bitUnique bitUnique) ?_)
  · intro i j x u v
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,w⟩ := List.mem_map.mp v
    exact (Action.go.inj w).2.2.symm
  · rintro ⟨x,y⟩ ⟨u,v⟩ w
    cases w
    rfl

theorem batchUnique (n) : (batch n).Nodup := by
  unfold batch
  apply chunks List.nodup_range
  · intro q
    unfold tables
    apply chunks (uniqueWords (uniquePairs (actionsUnique q) (actionsUnique q)) q)
    · exact fun _ => maps (uniqueWords bitUnique _) (by simp)
    · intro i j p x y
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
      obtain ⟨_,_,w⟩ := List.mem_map.mp y
      exact (Job.mk.inj w).1.symm
  · intro i j p x y
    obtain ⟨m,h,v⟩ := List.mem_flatMap.mp x
    obtain ⟨m',h',v'⟩ := List.mem_flatMap.mp y
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    obtain ⟨_,_,w⟩ := List.mem_map.mp v'
    exact (memTables.mp h).1.symm.trans ((congrArg List.length
      (Job.mk.inj w).1.symm).trans (memTables.mp h').1)

theorem unique (r) : (roster r).Nodup := by
  induction r with
  | zero => exact List.nodup_nil
  | succ r ih =>
    rw [roster,List.nodup_append]
    refine ⟨ih,batchUnique r,?_⟩
    rintro a u b v rfl
    exact Nat.ne_of_lt (memRoster.mp u).2 (memBatch.mp v).2
end Dovetail

/- DovetailSize -/
namespace Dovetail

theorem flats {α β : Type} {xs : List α} {g : α → List β} {n}
    (e : ∀ x, (g x).length = n) : (xs.flatMap g).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.flatMap_cons,List.length_append,e,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pairsLen {α β : Type} (x : List α) (y : List β) :
    (pairs x y).length = x.length*y.length :=
  flats (fun _ => List.length_map _)

theorem wordsLen {α : Type} (x : List α) (k : Nat) :
    (words x k).length = x.length^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [words,Nat.pow_succ,Nat.mul_comm]
    exact flats (fun _ => (List.length_map _).trans ih)

theorem actionCount (q : Nat) : (actions q).length = q*4+1 := by
  rw [actions,List.length_cons,flats (n:=4) (xs:=List.range q) (g:=fun t => (pairs bits bits).map fun p => Action.go p.1 p.2 t) (fun _ => (List.length_map _).trans rfl),
    List.length_range]

theorem tableCount (q : Nat) :
    (tables q).length = ((q*4+1)*(q*4+1))^q := by
  rw [tables,wordsLen,pairsLen,actionCount]

theorem batchCount (n) : (batch n).length = ((List.range (n+1)).map (jobs n)).sum := by
  rw [batch,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [flats (n:=2^(n-q)) (xs:=tables q)
    (g:=fun m => (words bits (n-q)).map fun w => Job.mk m w)
    (fun _ => (List.length_map _).trans (wordsLen bits (n-q))),
    tableCount]
  rfl

theorem widthBound (n) : 2^n ≤ (batch n).length := by
  have h : jobs n 0 = 2^n := by simp [jobs]
  have a := List.mem_map_of_mem (f:=jobs n)
    (List.mem_range.mpr (Nat.zero_lt_succ n))
  rw [batchCount,← h]
  generalize (List.range (n+1)).map (jobs n) = xs at *
  induction xs with
  | nil => cases a
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp a with e | e
    · rw [e]
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem roundSize (n) : (flags n).length = (roster n).length := by
  rw [observations,List.length_map]

theorem rosterBound (n) : 2^n ≤ (roster n).length+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [roster,List.length_append,Nat.pow_succ]
    have := widthBound n
    omega

theorem extent (t : Nat) : 2^t ≤ (trace (t+1)).length - 1 ∨ t = 0 := by
  cases t with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    rw [trace,List.length_append,roundSize]
    have := rosterBound (n+1+1)
    rw [Nat.pow_succ] at this
    have u : 1 ≤ 2^(n+1) := Nat.two_pow_pos _
    have v : n+1 < 2^(n+1) := Nat.lt_two_pow_self
    omega

theorem mammoth {t} (h : 0 < t) : 2^(2^t) ≤ output (t+1) :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) ((extent t).resolve_right (Nat.ne_of_gt h)))
    (bitLength t).1
end Dovetail

/- DovetailCoverage -/
namespace TreeColors
open Dovetail
noncomputable section
attribute [local irreducible] hundredFifthEntry hundredSixthEntry Code.width

theorem hundredSixthScript :
    ∃ l : List Code.Op, Code.legal l ∧ l.length ≤ 6717 ∧ Code.request l = hundredFifthEntry := by
  obtain ⟨l,h,e⟩ := Code.hasR105.padScript (d:=6717) (Nat.le_refl _)
  obtain ⟨a,b⟩ := memWords.mp h
  exact ⟨l,b,Nat.le_of_eq a,e⟩

theorem hundredSixthWidth : hundredFifthEntry < Code.width :=
  Code.hasR105.funded (by decide)

/-- The state count and input length share one budget. For every admissible
machine and input in it, a low bit answers the unbounded halting question. -/
theorem hundredSixthDecodes {p : Job} (h : p.valid) (c : p.cost ≤ hundredFifthEntry) :
    hundredSixthEntry.testBit (address p) = true ↔ Stops p := by
  unfold hundredSixthEntry
  exact settles h (Nat.lt_of_le_of_lt c hundredSixthWidth)

theorem hundredSixthStable {r} (u : finish Code.width ≤ r)
    {p : Job} (h : p.valid) (c : p.cost ≤ hundredFifthEntry) :
    (output r).testBit (address p) = hundredSixthEntry.testBit (address p) := by
  have a := solves h (Nat.lt_of_le_of_lt c hundredSixthWidth) u
  have b := hundredSixthDecodes h c
  exact Bool.eq_iff_iff.mpr (a.trans b.symm)

theorem hundredSixthFirst :
    Final Code.width (finish Code.width) ∧
      ∀ r, Final Code.width r → finish Code.width ≤ r :=
  ⟨cutoff.mp (Nat.le_refl _), fun _ => cutoff.mpr⟩
end
end TreeColors

/- DovetailRank -/
namespace TreeColors.Summit
open ArrowRows
noncomputable section
attribute [local irreducible] Fusion.medium Fusion.Bridge.index
  hundredFifthEntry hundredSixthEntry

/-- A measuring instrument for the common chart, not part of the machine. -/
def rank106 (x : Nat) := Fusion.mass 1 (x + 4096)
end
end TreeColors.Summit

/- DovetailRulers -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open TreeColors

theorem hasRpt : Knows.{0} (@repeatOp Nat) 19 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  let s3 := extend s2 Nat
  have u0 := hasLoopN.any s3
  have u1 := variableHere s2 Nat
  have u2 := app00 u0 u1
  let s4 := extend s3 Nat
  have u3 := variableHere home (Nat → Nat)
  have u4 := u3.pull Nat
  have u5 := u4.pull Nat
  have u6 := u5.pull Nat
  have u7 := u6.pull Nat
  have u8 := variableHere s4 Nat
  have u9 := app00 u7 u8
  have u10 := lam00 u9
  have u11 := lam00 u10
  have u12 := app00 u2 u11
  have u13 := variableHere s1 Nat
  have u14 := u13.pull Nat
  have u15 := app00 u12 u14
  have u16 := lam00 u15
  have u17 := lam00 u16
  have u18 := lam00 u17
  refine Has.same.{0,_} u18 ?_
  intro _
  funext f j x
  induction j with
  | zero => rfl
  | succ i ih => rw [repeatOp,loop,ih]

theorem hasUp : Knows.{0} (TreeColors.arrows) 36 := by
  let s1 := extend home Nat
  have u0 := hasLoopR.any s1
  have u1 := hasMul.any s1
  have u2 := variableHere home Nat
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  let s2 := extend s1 Nat
  let s3 := extend s2 (Nat → Nat)
  let s4 := extend s3 Nat
  have u5 := hasRpt.any s4
  have u6 := variableHere s2 (Nat → Nat)
  have u7 := u6.pull Nat
  have u8 := app00 u5 u7
  have u9 := variableHere s3 Nat
  have u10 := app00 u8 u9
  have u11 := hasOne.any s4
  have u12 := app00 u10 u11
  have u13 := lam00 u12
  have u14 := lam00 u13
  have u15 := lam00 u14
  have u16 := app00 u4 u15
  have u17 := lam00 u16
  refine Has.same.{0,_} u17 ?_
  intro _
  funext a i
  induction i with
  | zero => rfl
  | succ j ih => rw [TreeColors.arrows,loop,ih]

theorem hasKnuthK : Knows.{0} (fun x => TreeColors.arrows x x x) 43 := by
  let s1 := extend home Nat
  have u0 := hasUp.any s1
  have u1 := variableHere home Nat
  have u2 := app00 u0 u1
  have u3 := app00 u2 u1
  have u4 := app00 u3 u1
  have u5 := lam00 u4
  exact u5

theorem hasUnit : Knows.{0} (PlotScale.unit) 47 := by
  let s1 := extend home Nat
  have u0 := hasUp.any s1
  have u1 := variableHere home Nat
  have u2 := app00 u0 u1
  have u3 := hasSub.any s1
  have u4 := app00 u3 u1
  have u5 := hasTwo.any s1
  have u6 := app00 u4 u5
  have u7 := app00 u2 u6
  have u8 := app00 u7 u1
  have u9 := lam00 u8
  exact u9

theorem hasF0 : Knows.{0} (ArrowRows.F) 72 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasUnit.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := app00 u4 u3
  have u6 := lam00 u5
  exact u6

theorem hasQ0 : Knows.{0} (ArrowRows.Q) 120 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasUnit.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u1 u3
  have u5 := app00 u2 u4
  have u6 := app00 u5 u3
  have u7 := lam00 u6
  exact u7

theorem hasZ0 : Knows.{0} (ArrowRows.Z) 147 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasQ0.any s1
  have u2 := app00 u0 u1
  have u3 := hasInc.any s1
  have u4 := variableHere home Nat
  have u5 := app00 u3 u4
  have u6 := app00 u2 u5
  have u7 := app00 u6 u4
  have u8 := lam00 u7
  exact u8

theorem hasY0 : Knows.{0} (ArrowRows.Y) 245 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasF0.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := hasZ0.any s1
  have u6 := app00 u5 u3
  have u7 := app00 u4 u6
  have u8 := lam00 u7
  exact u8

theorem hasStepR : Knows.{0} (ArrowRows.step) 76 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  have u0 := hasRpt.any s2
  have u1 := hasUnit.any s2
  have u2 := app00 u0 u1
  have u3 := variableHere home (Nat → Nat)
  have u4 := u3.pull Nat
  have u5 := variableHere s1 Nat
  have u6 := app00 u4 u5
  have u7 := app00 u2 u6
  have u8 := app00 u7 u5
  have u9 := lam00 u8
  have u10 := lam00 u9
  exact u10

theorem hasTier : Knows.{0} (Altitude.tier) 34 := by
  let s1 := extend home (Nat → Nat)
  have u0 := hasLoopR.any s1
  have u1 := variableHere home (Nat → Nat)
  have u2 := app00 u0 u1
  let s2 := extend s1 Nat
  let s3 := extend s2 (Nat → Nat)
  let s4 := extend s3 Nat
  have u3 := hasRpt.any s4
  have u4 := variableHere s2 (Nat → Nat)
  have u5 := u4.pull Nat
  have u6 := app00 u3 u5
  have u7 := variableHere s3 Nat
  have u8 := app00 u6 u7
  have u9 := app00 u8 u7
  have u10 := lam00 u9
  have u11 := lam00 u10
  have u12 := lam00 u11
  have u13 := app00 u2 u12
  have u14 := lam00 u13
  refine Has.same.{0,_} u14 ?_
  intro _
  funext a i
  induction i with
  | zero => rfl
  | succ j ih => rw [Altitude.tier,loop,ih]

theorem hasEight : Knows.{0} ((8:Nat)) 7 := by
  have u0 := hasPow.any home
  have u1 := hasTwo.any home
  have u2 := app00 u0 u1
  have u3 := hasInc.any home
  have u4 := app00 u3 u1
  have u5 := app00 u2 u4
  exact u5

theorem hasScale : Knows.{0} (Altitude.scale) 302 := by
  have u0 := hasLoopR.any home
  have u1 := hasY0.any home
  have u2 := app00 u0 u1
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Nat)
  let s3 := extend s2 Nat
  have u3 := hasTier.any s3
  have u4 := variableHere s1 (Nat → Nat)
  have u5 := u4.pull Nat
  have u6 := app00 u3 u5
  have u7 := hasDiv.any s3
  have u8 := variableHere s2 Nat
  have u9 := app00 u7 u8
  have u10 := hasEight.any s3
  have u11 := app00 u9 u10
  have u12 := app00 u6 u11
  have u13 := app00 u12 u8
  have u14 := lam00 u13
  have u15 := lam00 u14
  have u16 := lam00 u15
  have u17 := app00 u2 u16
  refine Has.same.{0,_} u17 ?_
  intro _
  funext i
  induction i with
  | zero => rfl
  | succ j ih => rw [Altitude.scale,loop,ih];rfl

theorem hasCount : Knows.{0} (Summit.count) 311 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  have u0 := hasScale.any s2
  have u1 := variableHere home (Nat → Nat)
  have u2 := u1.pull Nat
  have u3 := variableHere s1 Nat
  have u4 := app00 u2 u3
  have u5 := app00 u0 u4
  have u6 := app00 u5 u3
  have u7 := lam00 u6
  have u8 := lam00 u7
  exact u8

theorem hasFourK : Knows.{0} ((4096:Nat)) 19 := by
  have u0 := hasPow.any home
  have u1 := hasTwo.any home
  have u2 := app00 u0 u1
  have u3 := hasAdd.any home
  have u4 := hasEight.any home
  have u5 := app00 u3 u4
  have u6 := hasMul.any home
  have u7 := app00 u6 u1
  have u8 := app00 u7 u1
  have u9 := app00 u5 u8
  have u10 := app00 u2 u9
  exact u10

theorem hasRank : Knows.{0} (Summit.rank106) 6446 := by
  let s1 := extend home Nat
  have u0 := hasMass.any s1
  have u1 := hasOne.any s1
  have u2 := app00 u0 u1
  have u3 := hasAdd.any s1
  have u4 := variableHere home Nat
  have u5 := app00 u3 u4
  have u6 := hasFourK.any s1
  have u7 := app00 u5 u6
  have u8 := app00 u2 u7
  have u9 := lam00 u8
  exact u9

theorem hasCharged : Knows.{0} (ArrowRows.step (Summit.count Summit.rank106)) 6835 := by
  have u0 := hasStepR.any home
  have u1 := hasCount.any home
  have u2 := hasRank.any home
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  exact u4

theorem hasUpper : Knows.{0} (Fusion.upper) 23 := by
  let s1 := extend home (Nat → Nat)
  let s2 := extend s1 Nat
  have u0 := hasLoopN.any s2
  have u1 := hasZero.any s2
  have u2 := app00 u0 u1
  let s3 := extend s2 Nat
  let s4 := extend s3 Nat
  have u3 := hasMax.any s4
  have u4 := variableHere s3 Nat
  have u5 := app00 u3 u4
  have u6 := variableHere home (Nat → Nat)
  have u7 := u6.pull Nat
  have u8 := u7.pull Nat
  have u9 := u8.pull Nat
  have u10 := variableHere s2 Nat
  have u11 := u10.pull Nat
  have u12 := app00 u9 u11
  have u13 := app00 u5 u12
  have u14 := lam00 u13
  have u15 := lam00 u14
  have u16 := app00 u2 u15
  have u17 := hasInc.any s2
  have u18 := variableHere s1 Nat
  have u19 := app00 u17 u18
  have u20 := app00 u16 u19
  have u21 := lam00 u20
  have u22 := lam00 u21
  refine Has.same.{0,_} u22 ?_
  intro _
  funext f x
  have p : ∀ j, loop 0 (fun i r : Nat => max r (f i)) j = Fusion.scan f j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Fusion.scan,loop,ih]
  exact p _

theorem hasWindow : Knows.{0} (Fusion.upper (ArrowRows.step (Summit.count Summit.rank106)) hundredFifthEntry) 13577 := by
  have u0 := hasUpper.any home
  have u1 := hasCharged.any home
  have u2 := app00 u0 u1
  have u3 := hasR105.any home
  have u4 := app00 u2 u3
  exact u4
end
end Dovetail.Code

/- DovetailVictory -/
namespace TreeColors
open ArrowRows Dovetail
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Summit.rank106 Code.width Dovetail.finish

theorem coverageSize {x n : Nat} (h : 0 < x) (e : x < n) :
    2^(2^x) ≤ Dovetail.record n := by
  have u := Nat.lt_of_lt_of_le e (width_le n)
  unfold Dovetail.record
  generalize finish n = t at *
  cases t with
  | zero => exact False.elim (Nat.not_lt_zero _ u)
  | succ t =>
    have z := Nat.le_of_lt_succ u
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) z)) (mammoth (Nat.lt_of_lt_of_le h z))
namespace Summit

theorem window106 {f : Rate} {x n : Nat} (h : x ≤ n) : f x ≤ Fusion.upper f n :=
  Fusion.scanned (Nat.lt_succ_of_le h)

theorem allotted106 {x} (h : x ≤ hundredFifthEntry) :
    step (count rank106) x < Code.width := by
  have ceiling := Code.hasWindow.funded (by decide)
  exact Nat.lt_of_le_of_lt (window106 h) ceiling

theorem measured106 {x} (w : fits x hundredFifthEntry) :
    2^(2^(step (count rank106) x)) ≤ hundredSixthEntry := by
  have h : 0 < step (count rank106) x :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (rowDoubles rank106 w.1)
  unfold hundredSixthEntry
  exact coverageSize h (allotted106 w.2)

theorem transfer106 {x} (w : fits x hundredFifthEntry) :
    fits (step (count rank106) x) hundredSixthEntry ∧
    step (count rank106) x < hundredSixthEntry := by
  have u := Nat.lt_trans Nat.lt_two_pow_self
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (measured106 w))
  have z := Nat.lt_of_le_of_lt (Nat.le_trans w.1 (Nat.le_mul_of_pos_left x (by decide : 0 < 2)))
    (rowDoubles rank106 w.1)
  exact ⟨⟨Nat.le_of_lt z,Nat.le_of_lt u⟩,u⟩
end Summit
namespace PlotScale

theorem hundredSixthJump :
    repeatOp unit (Summit.count Summit.rank106 hundredFifthEntry) hundredFifthEntry <
      hundredSixthEntry :=
  (Summit.transfer106 ⟨hundredFifthLarge,Nat.le_refl _⟩).2
end PlotScale

theorem hundredSixthWins : hundredFifthEntry < hundredSixthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) hundredFifthLarge))
    (Fresh.single hundredFifthLarge PlotScale.hundredSixthJump)

theorem hundredSixthLarge : 256 ≤ hundredSixthEntry :=
  Nat.le_trans hundredFifthLarge (Nat.le_of_lt hundredSixthWins)
end
end TreeColors

/- DovetailTables -/
namespace Dovetail

abbrev Next := Nat → Bool → Nat

abbrev Mask := Nat → Bool → Bool

abbrev Query := Nat → List Bool → List Bool → Prop

def actionAt (q : Nat) (d : Next) (x y : Mask) (s : Nat) (b : Bool) : Action :=
  if d s b < q then .go (x s b) (y s b) (d s b) else .halt

def table (q : Nat) (d : Next) (x y : Mask) : Machine :=
  (List.range q).map fun s => (actionAt q d x y s false,actionAt q d x y s true)

theorem tableSize (q d x y) : (table q d x y).length = q := by
  rw [table,List.length_map,List.length_range]

theorem safeAction (q d x y s b) : (actionAt q d x y s b).legal q := by
  unfold actionAt
  split
  next h => exact h
  exact True.intro

theorem tableValid (q d x y i) : Job.valid ⟨table q d x y,i⟩ := by
  intro r h
  change r ∈ table q d x y at h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  dsimp only
  rw [tableSize]
  exact ⟨safeAction _ _ _ _ _ _,safeAction _ _ _ _ _ _⟩

def actionOf (m : Machine) (i : Nat) (b : Bool) : Action :=
  match m[i]? with
  | none => .halt
  | some (x,y) => if b then y else x

def target (q : Nat) : Action → Nat
  | .halt => q
  | .go _ _ t => t

def paint : Action → Bool
  | .halt => false
  | .go b _ _ => b

def motion : Action → Bool
  | .halt => false
  | .go _ r _ => r

theorem reassemble {a : Action} {q} (h : a.legal q) :
    (if target q a < q then Action.go (paint a) (motion a) (target q a)
     else Action.halt) = a := by
  cases a with
  | halt => simp [target]
  | go b r t =>
    rw [target,ite_eq_left (show t < q from h)]
    rfl

theorem completeTable {p : Job} (a : p.valid) :
    ∃ (d : Next) (x y : Mask), table p.code.length d x y = p.code := by
  refine ⟨fun i b => target p.code.length (actionOf p.code i b),
    fun i b => paint (actionOf p.code i b),fun i b => motion (actionOf p.code i b),?_⟩
  apply List.ext_getElem (tableSize _ _ _ _)
  intro i _ h
  have e := a _ (List.getElem_mem h)
  simp only [table,List.getElem_map,List.getElem_range]
  simp only [actionAt,actionOf,List.getElem?_eq_getElem h,Bool.false_eq_true,
    ite_false,ite_true,reassemble e.1,reassemble e.2]

theorem decodeAction (q d x y s l r) :
    instruction (table q d x y) ⟨s,l,r⟩ =
    if s < q then actionAt q d x y s (r.headD false) else .halt := by
  unfold instruction
  dsimp only
  by_cases e : s < q
  · rw [ite_eq_left e]
    have hs : s < (table q d x y).length := (tableSize q d x y).symm ▸ e
    rw [List.getElem?_eq_getElem hs]
    simp only [table,List.getElem_map,List.getElem_range]
    cases r.headD false <;> rfl
  · rw [ite_eq_right e,List.getElem?_eq_none (by rw [tableSize];omega)]
end Dovetail

/- DovetailInterpreter -/
namespace Dovetail

def walk (m : Machine) : Nat → Option Head → Option Head
  | 0, h => h
  | t+1, h => walk m t (step m h)

theorem blankWalk (m t) : walk m t none = none := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem walkStep (m t h) : walk m t (step m h) = step m (walk m t h) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => exact ih (step m h)

theorem walkStart (p t) : walk p.code t (start p) = run p t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,walkStep,ih,run]
open Classical
noncomputable section

def propagation (q : Nat) (d : Next) (x y : Mask) (f : Query)
    (s : Nat) (l r : List Bool) : Prop :=
  let b := r.headD false
  let a := d s b
  Code.branch (s < q)
    (Code.branch (a < q)
      (Code.branch (y s b = true)
        (f a (x s b :: l) r.tail)
        (f a l.tail (l.headD false :: x s b :: r.tail))) True) True

def look (q : Nat) (d : Next) (x y : Mask) :=
  Code.loop (fun (_ : Nat) (_ _ : List Bool) => False)
    (fun _ => propagation q d x y)

theorem lookWalk (q d x y t s l r) :
    look q d x y t s l r ↔ walk (table q d x y) t (some ⟨s,l,r⟩) = none := by
  unfold look
  induction t generalizing s l r with
  | zero => simp [Code.loop,walk]
  | succ t ih =>
    rw [Code.loop,walk,step,decodeAction]
    by_cases g : s < q
    · by_cases h : d s (r.headD false) < q
      · cases v : y s (r.headD false) <;>
          simp only [actionAt,propagation,Code.branch,ite_eq_left g,ite_eq_left h,v,ih] <;> simp
      · simp only [actionAt,propagation,Code.branch,ite_eq_left g,ite_eq_right h,blankWalk] <;> simp
    · simp [propagation,Code.branch,g,blankWalk]

def observedBy (q d x y i t) := look q d x y t 0 [] i

theorem observedRun (q d x y i t) :
    observedBy q d x y i t ↔ run ⟨table q d x y,i⟩ t = none := by
  rw [observedBy,lookWalk,← walkStart]
  rfl
end
end Dovetail

/- DovetailDecision -/
namespace Dovetail
open Classical
noncomputable section

/-- A finitary table has many infinite extensions. They all perform
the same test. Extensional equality in the allocation language suffices
for quantification over the extensions and over the steps. -/
def certified (n r : Nat) : Prop :=
  n+1 ≤ r ∧ ∀ (q : Nat) (d : Next) (x y : Mask) (i : List Bool),
    ¬ (q+i.length ≤ n ∧ ¬ ∀ t, ¬ observedBy q d x y i t) ∨
      observedBy q d x y i (r - (q+i.length))

theorem observes {q d x y i} :
    (¬ ∀ t, ¬ observedBy q d x y i t) ↔ Stops ⟨table q d x y,i⟩ := by
  simp only [observedRun,Stops,not_forall,not_not]

theorem certifiedIff (n r) : certified n r ↔ finish (n+1) ≤ r := by
  rw [cutoff]
  constructor
  · rintro ⟨l,f⟩
    refine ⟨l,fun p h c s => ?_⟩
    obtain ⟨d,x,y,e⟩ := completeTable h
    have g := f p.code.length d x y p.input
    rw [observes,observedRun,e] at g
    exact g.resolve_left (not_not.mpr ⟨Nat.le_of_lt_succ c,s⟩)
  · rintro ⟨l,f⟩
    refine ⟨l,fun q d x y i => ?_⟩
    rw [observes,observedRun]
    apply Classical.or_iff_not_imp_left.mpr
    rw [not_not]
    rintro ⟨c,s⟩
    have g := f _ (tableValid q d x y i) (by
      simp only [Job.cost,tableSize]
      exact Nat.lt_succ_of_le c) s
    simp only [Job.cost,tableSize] at g
    exact g

def isFirst (n r : Nat) : Prop :=
  certified n r ∧ ∀ t, ¬ certified n t ∨ r ≤ t

theorem firstIff (n r) : isFirst n r ↔ r = finish (n+1) := by
  simp only [isFirst,certifiedIff]
  constructor
  · rintro ⟨a,h⟩
    exact Nat.le_antisymm ((h _).resolve_left (not_not.mpr (Nat.le_refl _))) a
  · rintro rfl
    exact ⟨Nat.le_refl _,fun _ => Classical.em _ |>.symm⟩

theorem pickTime (n : Nat) : Code.select (isFirst n) 0 = finish (n+1) := by
  have e : ∃ r, isFirst n r := ⟨_,(firstIff n _).mpr rfl⟩
  rw [Code.select,dite_eq_left e]
  exact (firstIff _ _).mp (choose_spec e)
end
end Dovetail

/- DovetailQuantifiers -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasNilB : Knows.{0} (([] : List Bool)) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=0) rfl))

theorem hasConsB : Knows.{0} (@List.cons Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=1) rfl))

theorem hasLengthB : Knows.{0} (@List.length Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=3) rfl))

theorem hasHeadB : Knows.{0} (@List.headD Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=4) rfl))

theorem hasTailB : Knows.{0} (@List.tail Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=5) rfl))

theorem hasEqB : Knows.{0} (@Eq Bool) 1 :=
  atom.{0} (singleOp.{0} (fits Bool) (List.mem_of_getElem? (i:=7) rfl))

theorem hasBranchP : Knows.{0} (@branch Prop) 1 :=
  atom.{0} (singleOp.{0} (fits Prop) (List.mem_of_getElem? (i:=9) rfl))

theorem hasLoopQ : Knows.{0} (@loop Dovetail.Query) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → (List Bool) → (List Bool) → Prop)) (List.mem_of_getElem? (i:=10) rfl))

theorem hasSelectN : Knows.{0} (@select Nat) 1 :=
  atom.{0} (singleOp.{0} (fits Nat) (List.mem_of_getElem? (i:=8) rfl))

theorem forallEq {A : Type} (p : A → Prop) : p = (fun _ => True) ↔ ∀ x, p x := by
  constructor
  · rintro rfl x
    exact True.intro
  · intro h
    funext x
    exact propext ⟨fun _ => True.intro,fun _ => h x⟩

theorem hasEqPredN : Knows.{0} (@Eq (Nat → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits (Nat → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllN : Knows.{0} (fun p : Nat → Prop => ∀ x, p x) 7 := by
  let s1 := extend home (Nat → Prop)
  have u0 := hasEqPredN.any s1
  have u1 := variableHere home (Nat → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 Nat
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)

theorem hasEqPredNext : Knows.{0} (@Eq ((Nat → Bool → Nat) → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits ((Nat → Bool → Nat) → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllNext : Knows.{0} (fun p : (Nat → Bool → Nat) → Prop => ∀ x, p x) 7 := by
  let s1 := extend home ((Nat → Bool → Nat) → Prop)
  have u0 := hasEqPredNext.any s1
  have u1 := variableHere home ((Nat → Bool → Nat) → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 (Nat → Bool → Nat)
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)

theorem hasEqPredMask : Knows.{0} (@Eq ((Nat → Bool → Bool) → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits ((Nat → Bool → Bool) → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllMask : Knows.{0} (fun p : (Nat → Bool → Bool) → Prop => ∀ x, p x) 7 := by
  let s1 := extend home ((Nat → Bool → Bool) → Prop)
  have u0 := hasEqPredMask.any s1
  have u1 := variableHere home ((Nat → Bool → Bool) → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 (Nat → Bool → Bool)
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)

theorem hasEqPredWord : Knows.{0} (@Eq ((List Bool) → Prop)) 1 :=
  atom.{0} (singleOp.{0} (fits ((List Bool) → Prop)) (List.mem_of_getElem? (i:=7) rfl))

theorem hasAllWord : Knows.{0} (fun p : (List Bool) → Prop => ∀ x, p x) 7 := by
  let s1 := extend home ((List Bool) → Prop)
  have u0 := hasEqPredWord.any s1
  have u1 := variableHere home ((List Bool) → Prop)
  have u2 := app00 u0 u1
  let s2 := extend s1 (List Bool)
  have u3 := hasYes.any s2
  have u4 := lam00 u3
  have u5 := app00 u2 u4
  have u6 := lam00 u5
  refine Has.same.{0,_} u6 ?_
  intro _
  funext p
  exact propext (forallEq p)
end
end Dovetail.Code

/- DovetailInversion -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth

theorem hasPropagate : Knows.{0} (propagation) 190 := by
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Bool → Nat)
  let s3 := extend s2 (Nat → Bool → Bool)
  let s4 := extend s3 (Nat → Bool → Bool)
  let s5 := extend s4 (Nat → (List Bool) → (List Bool) → Prop)
  let s6 := extend s5 Nat
  let s7 := extend s6 (List Bool)
  let s8 := extend s7 (List Bool)
  have u0 := hasBranchP.any s8
  have u1 := hasLt.any s8
  have u2 := variableHere s5 Nat
  have u3 := u2.pull (List Bool)
  have u4 := u3.pull (List Bool)
  have u5 := app00 u1 u4
  have u6 := variableHere home Nat
  have u7 := u6.pull (Nat → Bool → Nat)
  have u8 := u7.pull (Nat → Bool → Bool)
  have u9 := u8.pull (Nat → Bool → Bool)
  have u10 := u9.pull (Nat → (List Bool) → (List Bool) → Prop)
  have u11 := u10.pull Nat
  have u12 := u11.pull (List Bool)
  have u13 := u12.pull (List Bool)
  have u14 := app00 u5 u13
  have u15 := app00 u0 u14
  have u16 := variableHere s1 (Nat → Bool → Nat)
  have u17 := u16.pull (Nat → Bool → Bool)
  have u18 := u17.pull (Nat → Bool → Bool)
  have u19 := u18.pull (Nat → (List Bool) → (List Bool) → Prop)
  have u20 := u19.pull Nat
  have u21 := u20.pull (List Bool)
  have u22 := u21.pull (List Bool)
  have u23 := app00 u22 u4
  have u24 := hasHeadB.any s8
  have u25 := variableHere s7 (List Bool)
  have u26 := app00 u24 u25
  have u27 := hasFf.any s8
  have u28 := app00 u26 u27
  have u29 := app00 u23 u28
  have u30 := app00 u1 u29
  have u31 := app00 u30 u13
  have u32 := app00 u0 u31
  have u33 := hasEqB.any s8
  have u34 := variableHere s3 (Nat → Bool → Bool)
  have u35 := u34.pull (Nat → (List Bool) → (List Bool) → Prop)
  have u36 := u35.pull Nat
  have u37 := u36.pull (List Bool)
  have u38 := u37.pull (List Bool)
  have u39 := app00 u38 u4
  have u40 := app00 u39 u28
  have u41 := app00 u33 u40
  have u42 := hasTt.any s8
  have u43 := app00 u41 u42
  have u44 := app00 u0 u43
  have u45 := variableHere s4 (Nat → (List Bool) → (List Bool) → Prop)
  have u46 := u45.pull Nat
  have u47 := u46.pull (List Bool)
  have u48 := u47.pull (List Bool)
  have u49 := app00 u48 u29
  have u50 := hasConsB.any s8
  have u51 := variableHere s2 (Nat → Bool → Bool)
  have u52 := u51.pull (Nat → Bool → Bool)
  have u53 := u52.pull (Nat → (List Bool) → (List Bool) → Prop)
  have u54 := u53.pull Nat
  have u55 := u54.pull (List Bool)
  have u56 := u55.pull (List Bool)
  have u57 := app00 u56 u4
  have u58 := app00 u57 u28
  have u59 := app00 u50 u58
  have u60 := variableHere s6 (List Bool)
  have u61 := u60.pull (List Bool)
  have u62 := app00 u59 u61
  have u63 := app00 u49 u62
  have u64 := hasTailB.any s8
  have u65 := app00 u64 u25
  have u66 := app00 u63 u65
  have u67 := app00 u44 u66
  have u68 := app00 u64 u61
  have u69 := app00 u49 u68
  have u70 := app00 u24 u61
  have u71 := app00 u70 u27
  have u72 := app00 u50 u71
  have u73 := app00 u59 u65
  have u74 := app00 u72 u73
  have u75 := app00 u69 u74
  have u76 := app00 u67 u75
  have u77 := app00 u32 u76
  have u78 := hasYes.any s8
  have u79 := app00 u77 u78
  have u80 := app00 u15 u79
  have u81 := app00 u80 u78
  have u82 := lam00 u81
  have u83 := lam00 u82
  have u84 := lam00 u83
  have u85 := lam00 u84
  have u86 := lam00 u85
  have u87 := lam00 u86
  have u88 := lam00 u87
  have u89 := lam00 u88
  exact u89

theorem hasLook : Knows.{0} (look) 220 := by
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Bool → Nat)
  let s3 := extend s2 (Nat → Bool → Bool)
  let s4 := extend s3 (Nat → Bool → Bool)
  have u0 := hasLoopQ.any s4
  let s5 := extend s4 Nat
  let s6 := extend s5 (List Bool)
  let s7 := extend s6 (List Bool)
  have u1 := hasNo.any s7
  have u2 := lam00 u1
  have u3 := lam00 u2
  have u4 := lam00 u3
  have u5 := app00 u0 u4
  let s8 := extend s4 Nat
  have u6 := hasPropagate.any s8
  have u7 := variableHere home Nat
  have u8 := u7.pull (Nat → Bool → Nat)
  have u9 := u8.pull (Nat → Bool → Bool)
  have u10 := u9.pull (Nat → Bool → Bool)
  have u11 := u10.pull Nat
  have u12 := app00 u6 u11
  have u13 := variableHere s1 (Nat → Bool → Nat)
  have u14 := u13.pull (Nat → Bool → Bool)
  have u15 := u14.pull (Nat → Bool → Bool)
  have u16 := u15.pull Nat
  have u17 := app00 u12 u16
  have u18 := variableHere s2 (Nat → Bool → Bool)
  have u19 := u18.pull (Nat → Bool → Bool)
  have u20 := u19.pull Nat
  have u21 := app00 u17 u20
  have u22 := variableHere s3 (Nat → Bool → Bool)
  have u23 := u22.pull Nat
  have u24 := app00 u21 u23
  have u25 := lam00 u24
  have u26 := app00 u5 u25
  have u27 := lam00 u26
  have u28 := lam00 u27
  have u29 := lam00 u28
  have u30 := lam00 u29
  exact u30

theorem hasObserve : Knows.{0} (observedBy) 257 := by
  let s1 := extend home Nat
  let s2 := extend s1 (Nat → Bool → Nat)
  let s3 := extend s2 (Nat → Bool → Bool)
  let s4 := extend s3 (Nat → Bool → Bool)
  let s5 := extend s4 (List Bool)
  let s6 := extend s5 Nat
  have u0 := hasLook.any s6
  have u1 := variableHere home Nat
  have u2 := u1.pull (Nat → Bool → Nat)
  have u3 := u2.pull (Nat → Bool → Bool)
  have u4 := u3.pull (Nat → Bool → Bool)
  have u5 := u4.pull (List Bool)
  have u6 := u5.pull Nat
  have u7 := app00 u0 u6
  have u8 := variableHere s1 (Nat → Bool → Nat)
  have u9 := u8.pull (Nat → Bool → Bool)
  have u10 := u9.pull (Nat → Bool → Bool)
  have u11 := u10.pull (List Bool)
  have u12 := u11.pull Nat
  have u13 := app00 u7 u12
  have u14 := variableHere s2 (Nat → Bool → Bool)
  have u15 := u14.pull (Nat → Bool → Bool)
  have u16 := u15.pull (List Bool)
  have u17 := u16.pull Nat
  have u18 := app00 u13 u17
  have u19 := variableHere s3 (Nat → Bool → Bool)
  have u20 := u19.pull (List Bool)
  have u21 := u20.pull Nat
  have u22 := app00 u18 u21
  have u23 := variableHere s5 Nat
  have u24 := app00 u22 u23
  have u25 := hasZero.any s6
  have u26 := app00 u24 u25
  have u27 := hasNilB.any s6
  have u28 := app00 u26 u27
  have u29 := variableHere s4 (List Bool)
  have u30 := u29.pull Nat
  have u31 := app00 u28 u30
  have u32 := lam00 u31
  have u33 := lam00 u32
  have u34 := lam00 u33
  have u35 := lam00 u34
  have u36 := lam00 u35
  have u37 := lam00 u36
  exact u37

theorem hasCertified : Knows.{0} (certified) 682 := by
  let s1 := extend home Nat
  let s2 := extend s1 Nat
  have u0 := hasAnd.any s2
  have u1 := hasLe.any s2
  have u2 := hasInc.any s2
  have u3 := variableHere home Nat
  have u4 := u3.pull Nat
  have u5 := app00 u2 u4
  have u6 := app00 u1 u5
  have u7 := variableHere s1 Nat
  have u8 := app00 u6 u7
  have u9 := app00 u0 u8
  have u10 := hasAllN.any s2
  let s3 := extend s2 Nat
  have u11 := hasAllNext.any s3
  let s4 := extend s3 (Nat → Bool → Nat)
  have u12 := hasAllMask.any s4
  let s5 := extend s4 (Nat → Bool → Bool)
  have u13 := hasAllMask.any s5
  let s6 := extend s5 (Nat → Bool → Bool)
  have u14 := hasAllWord.any s6
  let s7 := extend s6 (List Bool)
  have u15 := hasOr.any s7
  have u16 := hasNot.any s7
  have u17 := hasAnd.any s7
  have u18 := hasLe.any s7
  have u19 := hasAdd.any s7
  have u20 := variableHere s2 Nat
  have u21 := u20.pull (Nat → Bool → Nat)
  have u22 := u21.pull (Nat → Bool → Bool)
  have u23 := u22.pull (Nat → Bool → Bool)
  have u24 := u23.pull (List Bool)
  have u25 := app00 u19 u24
  have u26 := hasLengthB.any s7
  have u27 := variableHere s6 (List Bool)
  have u28 := app00 u26 u27
  have u29 := app00 u25 u28
  have u30 := app00 u18 u29
  have u31 := u4.pull Nat
  have u32 := u31.pull (Nat → Bool → Nat)
  have u33 := u32.pull (Nat → Bool → Bool)
  have u34 := u33.pull (Nat → Bool → Bool)
  have u35 := u34.pull (List Bool)
  have u36 := app00 u30 u35
  have u37 := app00 u17 u36
  have u38 := hasAllN.any s7
  let s8 := extend s7 Nat
  have u39 := hasNot.any s8
  have u40 := hasObserve.any s8
  have u41 := u24.pull Nat
  have u42 := app00 u40 u41
  have u43 := variableHere s3 (Nat → Bool → Nat)
  have u44 := u43.pull (Nat → Bool → Bool)
  have u45 := u44.pull (Nat → Bool → Bool)
  have u46 := u45.pull (List Bool)
  have u47 := u46.pull Nat
  have u48 := app00 u42 u47
  have u49 := variableHere s4 (Nat → Bool → Bool)
  have u50 := u49.pull (Nat → Bool → Bool)
  have u51 := u50.pull (List Bool)
  have u52 := u51.pull Nat
  have u53 := app00 u48 u52
  have u54 := variableHere s5 (Nat → Bool → Bool)
  have u55 := u54.pull (List Bool)
  have u56 := u55.pull Nat
  have u57 := app00 u53 u56
  have u58 := u27.pull Nat
  have u59 := app00 u57 u58
  have u60 := variableHere s7 Nat
  have u61 := app00 u59 u60
  have u62 := app00 u39 u61
  have u63 := lam00 u62
  have u64 := app00 u38 u63
  have u65 := app00 u16 u64
  have u66 := app00 u37 u65
  have u67 := app00 u16 u66
  have u68 := app00 u15 u67
  have u69 := hasObserve.any s7
  have u70 := app00 u69 u24
  have u71 := app00 u70 u46
  have u72 := app00 u71 u51
  have u73 := app00 u72 u55
  have u74 := app00 u73 u27
  have u75 := hasSub.any s7
  have u76 := u7.pull Nat
  have u77 := u76.pull (Nat → Bool → Nat)
  have u78 := u77.pull (Nat → Bool → Bool)
  have u79 := u78.pull (Nat → Bool → Bool)
  have u80 := u79.pull (List Bool)
  have u81 := app00 u75 u80
  have u82 := app00 u81 u29
  have u83 := app00 u74 u82
  have u84 := app00 u68 u83
  have u85 := lam00 u84
  have u86 := app00 u14 u85
  have u87 := lam00 u86
  have u88 := app00 u13 u87
  have u89 := lam00 u88
  have u90 := app00 u12 u89
  have u91 := lam00 u90
  have u92 := app00 u11 u91
  have u93 := lam00 u92
  have u94 := app00 u10 u93
  have u95 := app00 u9 u94
  have u96 := lam00 u95
  have u97 := lam00 u96
  exact u97

theorem hasIsFirst : Knows.{0} (isFirst) 1400 := by
  let s1 := extend home Nat
  let s2 := extend s1 Nat
  have u0 := hasAnd.any s2
  have u1 := hasCertified.any s2
  have u2 := variableHere home Nat
  have u3 := u2.pull Nat
  have u4 := app00 u1 u3
  have u5 := variableHere s1 Nat
  have u6 := app00 u4 u5
  have u7 := app00 u0 u6
  have u8 := hasAllN.any s2
  let s3 := extend s2 Nat
  have u9 := hasOr.any s3
  have u10 := hasNot.any s3
  have u11 := hasCertified.any s3
  have u12 := u3.pull Nat
  have u13 := app00 u11 u12
  have u14 := variableHere s2 Nat
  have u15 := app00 u13 u14
  have u16 := app00 u10 u15
  have u17 := app00 u9 u16
  have u18 := hasLe.any s3
  have u19 := u5.pull Nat
  have u20 := app00 u18 u19
  have u21 := app00 u20 u14
  have u22 := app00 u17 u21
  have u23 := lam00 u22
  have u24 := app00 u8 u23
  have u25 := app00 u7 u24
  have u26 := lam00 u25
  have u27 := lam00 u26
  exact u27

theorem hasFinish : Knows.{0} (fun n => finish (n+1)) 1407 := by
  let s1 := extend home Nat
  have u0 := hasSelectN.any s1
  have u1 := hasIsFirst.any s1
  have u2 := variableHere home Nat
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  have u5 := hasZero.any s1
  have u6 := app00 u4 u5
  have u7 := lam00 u6
  refine Has.same.{0,_} u7 ?_
  intro _
  funext n
  exact pickTime n
end
end Dovetail.Code

/- DovetailLadder -/
namespace TreeColors.Horizon
open Dovetail
noncomputable section

def waitFor (n : Nat) := finish (n+1)

def rung := Altitude.tier waitFor

def reach (x : Nat) := rung x x

def rush (x : Nat) := repeatOp Canopy.Witness.K x x

def distance (x : Nat) := reach (rush x)

def span (x : Nat) := 105 * x * 10^(distance x + 1)

theorem extensible {x y : Nat} (h : x ≤ y) : waitFor x ≤ waitFor y := by
  have a := @Dovetail.cutoff (y+1) (finish (y+1)) |>.mp (Nat.le_refl _)
  exact cutoff.mpr ⟨Nat.le_trans (Nat.succ_le_succ h) a.1,fun p g c =>
    a.2 p g (Nat.lt_of_lt_of_le c (Nat.succ_le_succ h))⟩

theorem above (n) : n < waitFor n := width_le _

theorem atLeast (k x : Nat) (h : 0 < x) : waitFor x ≤ rung k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have q (m : Nat) : x ≤ repeatOp (rung k) m x := by
      induction m with
      | zero => exact Nat.le_refl _
      | succ i w =>
        rw [repeatOp]
        exact Nat.le_trans w (Nat.le_of_lt
          (Nat.lt_of_lt_of_le (above _) (ih _ (Nat.lt_of_lt_of_le h w))))
    suffices p : ∀ m, waitFor x ≤ repeatOp (rung k) (m+1) x by
      cases x with
      | zero => exact False.elim (Nat.lt_irrefl _ h)
      | succ i => exact p i
    intro m
    rw [repeatOp]
    exact Nat.le_trans (extensible (q m)) (ih _ (Nat.lt_of_lt_of_le h (q m)))

theorem level (n) (h : 0 < n) : waitFor n ≤ reach n := atLeast n n h

theorem climb {x : Nat} (e : hundredFourthEntry ≤ x) : x < rush x :=
  Fusion.Bridge.repeated Fusion.Bridge.kGrows e
    (Nat.lt_of_lt_of_le (by decide) (Fusion.Bridge.twoBelow e))

theorem change {x : Nat} (e : hundredFourthEntry ≤ x) : rush x < distance x :=
  Nat.lt_of_lt_of_le (above _) (level _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (climb e)))

theorem coversWait {x : Nat} (e : hundredFourthEntry ≤ x) : waitFor x ≤ distance x :=
  Nat.le_trans (extensible (Nat.le_of_lt (climb e)))
    (level _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (climb e)))

theorem spread {x : Nat} (p : 0 < x) : distance x < span x := by
  have w : distance x < 2^(distance x+1) :=
    Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le w (Nat.le_trans (Nat.pow_le_pow_left (by decide) _)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p)))
end
end TreeColors.Horizon

/- DovetailFinance -/
namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z
attribute [local irreducible] alphabet pools pages width depth
open TreeColors TreeColors.Horizon
attribute [local irreducible] hundredFifthEntry

theorem hasTen : Knows.{0} ((10 : Nat)) 11 := by
  have u0 := hasAdd.any home
  have u1 := hasTwo.any home
  have u2 := app00 u0 u1
  have u3 := hasEight.any home
  have u4 := app00 u2 u3
  exact u4

theorem hasTimes : Knows.{0} ((105 : Nat)) 35 := by
  have u0 := hasInc.any home
  have u1 := hasAdd.any home
  have u2 := hasMul.any home
  have u3 := hasTen.any home
  have u4 := app00 u2 u3
  have u5 := app00 u4 u3
  have u6 := app00 u1 u5
  have u7 := hasTwo.any home
  have u8 := app00 u1 u7
  have u9 := app00 u8 u7
  have u10 := app00 u6 u9
  have u11 := app00 u0 u10
  exact u11

theorem hasRung : Knows.{0} (rung) 1442 := by
  have u0 := hasTier.any home
  have u1 := hasFinish.any home
  have u2 := app00 u0 u1
  exact u2

theorem hasReach : Knows.{0} (reach) 1447 := by
  let s1 := extend home Nat
  have u0 := hasRung.any s1
  have u1 := variableHere home Nat
  have u2 := app00 u0 u1
  have u3 := app00 u2 u1
  have u4 := lam00 u3
  exact u4

theorem hasRush : Knows.{0} (rush) 68 := by
  let s1 := extend home Nat
  have u0 := hasRpt.any s1
  have u1 := hasKnuthK.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := app00 u4 u3
  have u6 := lam00 u5
  exact u6

theorem hasDistance : Knows.{0} (distance) 1519 := by
  let s1 := extend home Nat
  have u0 := hasReach.any s1
  have u1 := hasRush.any s1
  have u2 := variableHere home Nat
  have u3 := app00 u1 u2
  have u4 := app00 u0 u3
  have u5 := lam00 u4
  exact u5

theorem hasSpan : Knows.{0} (Horizon.span) 1580 := by
  let s1 := extend home Nat
  have u0 := hasMul.any s1
  have u1 := hasTimes.any s1
  have u2 := app00 u0 u1
  have u3 := variableHere home Nat
  have u4 := app00 u2 u3
  have u5 := app00 u0 u4
  have u6 := hasPow.any s1
  have u7 := hasTen.any s1
  have u8 := app00 u6 u7
  have u9 := hasInc.any s1
  have u10 := hasDistance.any s1
  have u11 := app00 u10 u3
  have u12 := app00 u9 u11
  have u13 := app00 u8 u12
  have u14 := app00 u5 u13
  have u15 := lam00 u14
  exact u15

theorem hasCapacity : Knows.{0} (Horizon.span hundredFifthEntry) 8298 := by
  have u0 := hasSpan.any home
  have u1 := hasR105.any home
  have u2 := app00 u0 u1
  exact u2
end
end Dovetail.Code

/- DovetailHorizon -/
namespace TreeColors
open Dovetail Horizon
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Code.width Dovetail.finish Horizon.span distance rush

/-- A much larger contributor. Its budget is an upper bound on length,
not a minimality claim. The longer words are padded with identities. -/
theorem hundredSixthFunding :
    ∃ l : List Code.Op, Code.legal l ∧ l.length = 8298 ∧
      Code.request l = Horizon.span hundredFifthEntry := by
  obtain ⟨l,h,e⟩ := Code.hasCapacity.padScript (d:=8298) (Nat.le_refl _)
  obtain ⟨a,b⟩ := memWords.mp h
  exact ⟨l,b,a,e⟩

theorem hundredSixthBudget : Horizon.span hundredFifthEntry < Code.width :=
  Code.hasCapacity.funded (by decide)

theorem hundredSixthDepth :
    hundredFifthEntry < rush hundredFifthEntry ∧
    rush hundredFifthEntry < distance hundredFifthEntry ∧
    distance hundredFifthEntry < Horizon.span hundredFifthEntry :=
  ⟨Horizon.climb (Nat.le_of_lt hundredFifthWins),Horizon.change (Nat.le_of_lt hundredFifthWins),
    Horizon.spread (Nat.lt_of_lt_of_le (by decide) hundredFifthLarge)⟩

theorem Horizon.haltCost {p : Job} {n} (h : p.valid) (c : p.cost ≤ n) :
    p.cost + delay p ≤ waitFor n := by
  unfold waitFor finish
  exact latest_le.mp (Nat.le_max_right _ _) p (memRoster.mpr ⟨h,Nat.lt_succ_of_le c⟩)

/-- At any lower cost level, even the last halt fits inside the
number of decimal zeros certified below. -/
theorem hundredSixthDelay {p : Job} (h : p.valid) (c : p.cost ≤ hundredFifthEntry) :
    p.cost + delay p ≤ distance hundredFifthEntry := by
  exact Nat.le_trans (Horizon.haltCost h c) (coversWait (Nat.le_of_lt hundredFifthWins))

theorem hundredSixthDeep {p : Job} (h : p.valid)
    (c : p.cost ≤ Horizon.span hundredFifthEntry) :
    hundredSixthEntry.testBit (address p) = true ↔ Stops p := by
  unfold hundredSixthEntry
  exact settles h (Nat.lt_of_le_of_lt c hundredSixthBudget)

theorem hundredSixthScale : 2^(2^(Horizon.span hundredFifthEntry)) ≤ hundredSixthEntry := by
  unfold hundredSixthEntry
  exact coverageSize (Nat.lt_of_le_of_lt (Nat.zero_le _) hundredSixthDepth.2.2)
    hundredSixthBudget
end
end TreeColors

/- DovetailSum -/
namespace TreeColors
open Dovetail Horizon
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Code.width Dovetail.finish Horizon.span distance rush

theorem Horizon.sumLimit {a : Nat} {xs : List Nat} (b : ∀ x ∈ xs, x ≤ a) :
    xs.sum ≤ xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y p => b y (List.mem_cons_of_mem _ p))
      (b x List.mem_cons_self)

theorem Horizon.prefixSum {xs : List Nat} (ord : List.Pairwise Nat.lt xs)
    {i : Nat} (h : i < xs.length) :
    xs[i] ≤ (xs.take (i+1)).sum ∧ (xs.take (i+1)).sum ≤ (i+1)*xs[i] := by
  have e : (xs.take (i+1)).length = i+1 := by
    rw [List.length_take,Nat.min_eq_left h]
  constructor
  · apply Code.paid
    have a : i < (xs.take (i+1)).length := by rw [e];exact Nat.lt_succ_self _
    exact List.mem_iff_getElem.mpr ⟨i,a,List.getElem_take⟩
  · have b : ∀ x ∈ xs.take (i+1), x ≤ xs[i] := by
      intro x hx
      obtain ⟨j,u,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take]
      rw [e] at u
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl | l
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp ord) j i (Nat.lt_trans l h) h l)
    have t := sumLimit b
    rw [e] at t
    exact t
end
end TreeColors

/- DovetailDigits -/
namespace Dovetail

theorem slotAt {A : Type} [DecidableEq A] {a : A} {l : List A} (e : a ∈ l) :
    l[l.idxOf a]? = some a := by
  have z := List.idxOf_lt_length_of_mem e
  rw [List.getElem?_eq_getElem z,List.getElem_idxOf z]

theorem inLeft {A : Type} {w : A} {l r : List A} {i : Nat} (e : l[i]? = some w) :
    (l ++ r)[i]? = some w := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp e
  rwa [List.getElem?_append_left h]

theorem inRight {A : Type} {w : A} {l r : List A} {i : Nat} (e : r[i]? = some w) :
    (l ++ r)[l.length+i]? = some w := by
  rwa [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem inBlock {A B : Type} {l : List A} {f : A → List B} {n : Nat}
    {a : A} {b : B} {i j : Nat} (same : ∀ x, (f x).length = n)
    (e : l[i]? = some a) (h : (f a)[j]? = some b) :
    (l.flatMap f)[i*n+j]? = some b := by
  induction l generalizing i with
  | nil => cases i <;> cases e
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      have z : x = a := Option.some.inj e
      rw [Nat.zero_mul,Nat.zero_add,z]
      exact inLeft h
    | succ i =>
      have t := inRight (l:=f x) (ih (i:=i) e)
      rw [same] at t
      rw [Nat.succ_mul,Nat.add_comm (i*n),Nat.add_assoc]
      exact t

theorem findWord {A : Type} [DecidableEq A] {letters s : List A}
    (h : ∀ a ∈ s, a ∈ letters) :
    (words letters s.length)[position letters s]? = some s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons,words,position]
    refine inBlock (fun c => (List.length_map _).trans (wordsLen letters _))
      (slotAt (h a List.mem_cons_self)) ?_
    rw [List.getElem?_map,ih (fun x m => h x (List.mem_cons_of_mem _ m))]
    rfl

theorem admittedCount (r) : (roster r).length = admitted r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [roster,List.length_append,batchCount,ih];rfl

theorem traceCount (r) : (trace r).length = size r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [trace,List.length_append,ih,roundSize,admittedCount];rfl
end Dovetail

/- DovetailLocation -/
namespace Dovetail

def sectionJobs (n q : Nat) :=
  (tables q).flatMap fun m => (words bits (n-q)).map fun w => Job.mk m w

theorem sectionLength (n q : Nat) : (sectionJobs n q).length = jobs n q := by
  rw [sectionJobs,flats (n:=2^(n-q)) (xs:=tables q)
    (g:=fun m => (words bits (n-q)).map fun w => Job.mk m w)
    (fun _ => (List.length_map _).trans (wordsLen bits (n-q))),tableCount]
  rfl

theorem sectionStart (n q : Nat) :
    ((List.range q).flatMap (sectionJobs n)).length = before n q := by
  rw [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun j _ => sectionLength n j)

theorem atSection {n q i : Nat} {p} (l : q ≤ n)
    (h : (sectionJobs n q)[i]? = some p) :
    (batch n)[before n q+i]? = some p := by
  have split : ∃ rest, List.range (n+1) = List.range q ++ [q] ++ rest := by
    let rest := (List.range (n-q)).map fun j => q+1+j
    refine ⟨rest,?_⟩
    rw [← List.range_succ,← List.range_add,Nat.add_comm (q+1)]
    congr 1
    omega
  obtain ⟨r,e⟩ := split
  change ((List.range (n+1)).flatMap (sectionJobs n))[_]? = some p
  rw [e,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,← sectionStart]
  exact inLeft (inRight h)

theorem location {p : Job} (v : p.valid) : locate p = address p := by
  apply Eq.symm
  apply (List.Nodup.getElem?_inj (seat v (Nat.lt_succ_self _)) (unique _)).mp
  rw [← fixedIndex v (Nat.lt_succ_self _),slotAt (memRoster.mpr ⟨v,Nat.lt_succ_self _⟩)]
  symm
  rw [roster]
  dsimp only [locate]
  rw [← admittedCount]
  apply inRight
  apply atSection (Nat.le_add_right _ _)
  unfold sectionJobs
  rw [Nat.add_sub_cancel_left]
  refine inBlock (fun m => (List.length_map _).trans (wordsLen bits _))
    (findWord (s:=p.code) (fun a h => memPairs.mpr
      ⟨memAct.mpr (v a h).1,memAct.mpr (v a h).2⟩)) ?_
  rw [List.getElem?_map,findWord (s:=p.input) (fun a _ => bitIn a)]
  rfl
end Dovetail

/- DovetailScanner -/
namespace Dovetail

/-- The leading bit marks the earliest observation. Thus the integer
itself tells a reader how to align the historical rows. -/
theorem occupied (r) (h : 0 < r) : (output r).log2 + 1 = (trace r).length := by
  cases r with
  | zero => cases h
  | succ t =>
    obtain ⟨a,b⟩ := bitLength t
    have u : 0 < output (t+1) := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) a
    have k : (trace (t+1)).length - 1 + 1 = (trace (t+1)).length := by
      obtain ⟨q,e⟩ := highBit t
      rw [e,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    have w := (Nat.log2_eq_iff (k:=(trace (t+1)).length-1) (Nat.ne_of_gt u)).mpr
      ⟨a,by rw [k]; exact b⟩
    rw [w,k]

theorem timeEnd (r) (h : 0 < r) : r ≤ ((output r).log2 + 2).log2 := by
  have a : (roster r).length ≤ (trace r).length := by
    cases r with
    | zero => exact Nat.le_refl _
    | succ i => rw [trace,List.length_append,roundSize];exact Nat.le_add_right _ _
  rw [Nat.le_log2 (by omega),Nat.add_assoc (output r).log2 1 1 |>.symm,occupied r h]
  exact Nat.le_trans (rosterBound r) (Nat.succ_le_succ a)

theorem traceMono {u v} (l : u ≤ v) : (trace u).length ≤ (trace v).length := by
  obtain ⟨z,e⟩ := history l
  rw [e,List.length_append]
  exact Nat.le_add_left _ _

/-- Past the last row, natural subtraction saturates at zero. Thus
the reader repeats the final observation at every later date. -/
theorem deposited {p : Job} (h : p.valid) {r} (c : p.cost < r) {t} (u : 0 < t) :
    digit (output r) p t = true ↔ run p (min t (r-p.cost)) = none := by
  rw [digit,occupied r (by omega),location h,← traceCount]
  by_cases z : p.cost+t ≤ r
  · rw [previousBit h (by omega : p.cost < p.cost+t) z,
      Nat.add_sub_cancel_left,Nat.min_eq_left (by omega),Option.isNone_iff_eq_none]
  · rw [Nat.sub_eq_zero_of_le (traceMono (by omega : r ≤ p.cost+t)),Nat.zero_add,
      bitAt h c,Nat.min_eq_right (by omega),Option.isNone_iff_eq_none]

theorem search {f : Nat → Bool} {k : Nat} (h : ∀ i, 0 < i → (f i = true ↔ k ≤ i))
    (lo hi : Nat) (u : 0 < lo) (a : lo ≤ k) (b : k ≤ hi) : bisect f lo hi = k := by
  rw [bisect]
  by_cases e : lo < hi
  · rw [ite_eq_left e]
    dsimp only
    split
    next yes => exact search h _ _ u a ((h _ (by omega)).mp yes)
    next no =>
      have v := mt (h _ (show 0 < (lo+hi)/2 by omega)).mpr no
      exact search h _ _ (by omega) (by omega) b
  · rw [ite_eq_right e]
    omega
termination_by hi-lo
decreasing_by all_goals omega
end Dovetail

/- DovetailTime -/
namespace Dovetail

theorem haltPositive {p : Job} (s : Stops p) : 0 < delay p := by
  have h := (delay_spec s).1
  cases e : delay p with
  | zero => rw [e] at h;cases h
  | succ => exact Nat.zero_lt_succ _

theorem recovered {p : Job} (h : p.valid) {r} (c : p.cost < r)
    (e : run p (r-p.cost) = none) : decode (output r) p = some (delay p) := by
  have s : Stops p := ⟨_,e⟩
  have a := (delay_spec s).2 _ e
  have u := haltPositive s
  have b := timeEnd r (by omega)
  rw [decode,location h,bitAt h c,ite_eq_left (Option.isNone_iff_eq_none.mpr e)]
  congr 1
  refine search ?_ _ _ (by decide) u (by omega)
  intro i z
  rw [deposited h c z]
  constructor
  · intro k
    exact Nat.le_trans ((delay_spec s).2 _ k) (Nat.min_le_left _ _)
  · intro k
    exact still (delay_spec s).1 (Nat.le_min.mpr ⟨k,a⟩)

theorem noReport {p : Job} (h : p.valid) {r} (c : p.cost < r) :
    decode (output r) p = none ↔ run p (r-p.cost) ≠ none := by
  rw [decode,location h,bitAt h c]
  cases run p (r-p.cost) <;> simp

/-- Decoding works without knowing the chosen width or stopping round.
Only the correctness proof uses the condition that a job is covered. -/
theorem exactTime {p : Job} (h : p.valid) {w} (c : p.cost < w) :
    (decode (record w) p = none ↔ ¬ Stops p) ∧
      ∀ t, decode (record w) p = some t ↔
        run p t = none ∧ ∀ j, run p j = none → t ≤ j := by
  have l := Nat.lt_of_lt_of_le c (width_le w)
  by_cases s : Stops p
  · have e := (cutoff.mp (Nat.le_refl (finish w))).2 _ h c s
    have a : decode (record w) p = some (delay p) := recovered h l e
    rw [a]
    refine ⟨by simp [s],fun t => ?_⟩
    rw [Option.some.injEq]
    constructor
    · rintro rfl;exact delay_spec s
    · rintro ⟨r,k⟩
      exact Nat.le_antisymm ((delay_spec s).2 _ r) (k _ (delay_spec s).1)
  · have a : decode (record w) p = none :=
      (noReport h l).mpr fun e => s ⟨_,e⟩
    rw [a]
    exact ⟨⟨fun _ => s,fun _ => rfl⟩,fun t =>
      ⟨(fun e => nomatch e),fun q => False.elim (s ⟨t,q.1⟩)⟩⟩
end Dovetail

/- DovetailResults -/
namespace TreeColors
open Dovetail Horizon
noncomputable section
attribute [local irreducible] hundredFourthEntry hundredFifthEntry hundredSixthEntry
  Code.width Dovetail.finish Horizon.span distance rush

/-- For any valid machine and data, every finite snapshot past its
admission gives it precisely one slot. Every step is eventually seen. -/
theorem hundredSixthSchedule (r : Nat) :
    (roster r).Nodup ∧ (∀ p : Job, p ∈ roster r ↔ p.valid ∧ p.cost < r) ∧
    round r = (roster r).map fun p => (p,run p (r-p.cost)) :=
  ⟨unique r,fun _ => memRoster,fair r⟩

theorem hundredSixthUniversal {p : Job} (h : p.valid) (t : Nat) (u : 0 < t) :
    (output (p.cost+t)).testBit (locate p) = (run p t).isNone := by
  rw [location h,bitAt h (by omega : p.cost < p.cost + t),Nat.add_sub_cancel_left]

theorem hundredSixthDistinct {p q : Job} (h : p.valid) (k : q.valid)
    (e : locate p = locate q) : p = q := by
  rw [location h,location k] at e
  exact addresses h k e

theorem hundredSixthCount (n) :
    (batch n).length = ((List.range (n+1)).map (jobs n)).sum ∧
    (trace n).length = size n ∧ 2^n ≤ admitted n + 1 :=
  ⟨batchCount n,traceCount n,by rw [← admittedCount];exact rosterBound n⟩

theorem hundredSixthTight {r} (a : Code.width ≤ r) (b : r < finish Code.width) :
    ∃ p : Job, p.valid ∧ p.cost < Code.width ∧ (output r).testBit (address p) = false ∧
      hundredSixthEntry.testBit (address p) = true := by
  unfold hundredSixthEntry
  exact notSooner a b

theorem hundredSixthTime {p : Job} (h : p.valid) (c : p.cost < Code.width) :
    (decode hundredSixthEntry p = none ↔ ¬ Stops p) ∧
      ∀ t, decode hundredSixthEntry p = some t ↔
        run p t = none ∧ ∀ j, run p j = none → t ≤ j := by
  unfold hundredSixthEntry
  exact exactTime h c

theorem hundredSixthAnswer {p : Job} (h : p.valid)
    (c : p.cost ≤ Horizon.span hundredFifthEntry) :
    (hundredSixthEntry.testBit (locate p) = true ↔ Stops p) ∧
    (decode hundredSixthEntry p = none ↔ ¬ Stops p) ∧
      ∀ t, decode hundredSixthEntry p = some t ↔
        run p t = none ∧ ∀ j, run p j = none → t ≤ j := by
  rw [location h]
  exact ⟨hundredSixthDeep h c,hundredSixthTime h (Nat.lt_of_le_of_lt c hundredSixthBudget)⟩
end
end TreeColors
