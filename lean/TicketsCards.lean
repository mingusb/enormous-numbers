import TicketsNetwork

namespace Tickets
open Classical
noncomputable section

abbrev wrap.{u} {A : Type u} (a : A) : Payload.{u} := ⟨A,a⟩

/-- One valuation supplies all digits of every address. -/
structure Digits.{i} where
  x : Payload.{i}
  y : Payload.{i}
  tail : List x.1
  output : Type i
  op : x.1 → output
  first : Type i
  second : Type i

structure Valuation where
  l : Address
  r : Address
  m : Nat
  n : Nat
  u : Digits.{0}
  v : Digits.{1}
  w : Digits.{2}
  z : Digits.{3}

def glyph0 (a : Payload.{0}) := ink 0 (wrap (ULift.up.{4} a))
def glyph1 (a : Payload.{1}) := ink 1 (wrap (ULift.up.{4} a))
def glyph2 (a : Payload.{2}) := ink 2 (wrap (ULift.up.{4} a))
def glyph3 (a : Payload.{3}) := ink 3 (wrap (ULift.up.{4} a))
def glyph4 {A : Type 4} (a : A) := ink 4 (wrap a)

def kind0 (A : Type 0) := glyph1 (wrap A)
def kind1 (A : Type 1) := glyph2 (wrap A)
def kind2 (A : Type 2) := glyph3 (wrap A)
def kind3 (A : Type 3) := glyph4 A
def numeral (n : Nat) := glyph0 (wrap n)

abbrev Display := Pattern Valuation

def fixed : List Address :=
  [glyph0 (wrap ()),glyph0 (wrap true),glyph0 (wrap True),
    kind0 Unit,kind0 Bool,kind0 Nat,kind0 Prop,kind1 Type,kind1 Payload.{0},
    kind2 (Type 1),kind2 Payload.{1},kind3 (Type 2),kind3 Payload.{2},numeral 0]

def initial : List Display :=
  [Valuation.l,Valuation.r,fun a => numeral a.m,fun a => numeral a.n,
   fun a => numeral (a.m+1),fun a => numeral (a.m+a.n),fun a => numeral (a.m*a.n)] ++
  fixed.map fun a _ => a

def values.{i} (k : Valuation → Digits.{i})
    (o : Payload.{i} → Address) (t : Type i → Address) (b : Payload.{i} → Address) :
    List Display :=
  [fun a => o (k a).x,fun a => o (k a).y,fun a => t (k a).x.1,fun a => b (k a).x,
   fun a => o (wrap (k a).op),fun a => t (k a).output,
   fun a => o (wrap ((k a).op (k a).x.2)),
   fun a => o (wrap (fun _ : (k a).x.1 => (k a).x.2)),
   fun a => o (wrap ((k a).x.2,(k a).y.2)),
   fun a => o (wrap (k a).tail),fun a => o (wrap ((k a).x.2 :: (k a).tail)),
   fun a => t (k a).first,fun a => t (k a).second,
   fun a => t ((k a).first × (k a).second),fun a => t ((k a).first → (k a).second),
   fun a => t (List (k a).first),fun a => o (wrap ([] : List (k a).first))]

def sky.{i,j} (k : Valuation → Digits.{i}) (v : Payload.{max i j} → Address)
    (t : Type (max i j) → Address) : List Display :=
  [fun a => v (wrap (ULift.up.{j} (k a).x.2)),fun a => t (ULift.{j} (k a).first)]

def deck0 := values Valuation.u glyph0 kind0 (fun x => glyph1 (wrap x)) ++
  sky.{0,0} Valuation.u glyph0 kind0 ++
  sky.{0,1} Valuation.u glyph1 kind1 ++
  sky.{0,2} Valuation.u glyph2 kind2 ++
  sky.{0,3} Valuation.u glyph3 kind3

def deck1 := values Valuation.v glyph1 kind1 (fun x => glyph2 (wrap x)) ++
  sky.{1,1} Valuation.v glyph1 kind1 ++
  sky.{1,2} Valuation.v glyph2 kind2 ++
  sky.{1,3} Valuation.v glyph3 kind3

def deck2 := values Valuation.w glyph2 kind2 (fun x => glyph3 (wrap x)) ++
  sky.{2,2} Valuation.w glyph2 kind2 ++
  sky.{2,3} Valuation.w glyph3 kind3

def deck3 := values Valuation.z glyph3 kind3 glyph4 ++
  sky.{3,3} Valuation.z glyph3 kind3

def cards := initial ++ deck0 ++ deck1 ++ deck2 ++ deck3

def doubles (l : List Display) :=
  l ++ l.flatMap fun a => l.map fun b t => paste (a t) (b t)

def origins := panel (doubles (doubles cards))

/-- One layer for each assignment of a direction to every ordered pair of cards. -/
def height := 4^(cards.length^2)

def start (i : Nat) : Cell := fun _ => numeral i

def schedule := (layers origins height).map fun f i => f (start i)

def total := memory (supply schedule)

end
end Tickets
