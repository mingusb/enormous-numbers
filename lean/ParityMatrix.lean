import Init

/-! A rectangle lights up if its row and its column both pass.
The target asks whether two polynomials over the field of two
elements have disjoint supports. Rectangles may cancel in pairs. -/

namespace Parity
open Classical
noncomputable section

abbrev Row := Nat → Bool
abbrev Space := Row → Prop
abbrev Strip := Row → Bool
abbrev Tile := Strip × Strip

def apart (x y : Row) := ∀ i, x i = true → y i = false

def paint (x y : Row) : List Tile → Bool
  | [] => false
  | a::l => (a.1 x && a.2 y) ^^ paint x y l

def correct (W : Space) (l : List Tile) :=
  ∀ x, W x → ∀ y, W y → paint x y l = decide (apart x y)

def rank (W : Space) :=
  if h : ∃ t, correct W t ∧ ∀ u, correct W u → t.length ≤ u.length
  then (choose h).length else 0

def zero : Row := fun _ => false
def plus (f g : Row) : Row := fun i => f i ^^ g i
def shift (f : Row) : Row := fun i => f (i+1)
def short (n : Nat) (f : Row) := ∀ i, n ≤ i → f i = false

inductive span (B : Space) : Row → Prop where
  | silent : span B zero
  | take {x : Row} (h : B x) (finite : ∃ n, short n x) : span B x
  | mix {x y : Row} : span B x → span B y → span B (plus x y)
  | down {x : Row} : span B x → span B (shift x)

end
end Parity
