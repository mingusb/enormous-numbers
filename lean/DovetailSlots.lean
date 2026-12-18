import TaggedData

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
