import FusionAtoms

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
