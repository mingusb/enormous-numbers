import ColorAck

/-! Finite oriented Wang tiles. The components of an edge colour are
just names. The only interior constraint is exact matching. -/
namespace TreeColors
noncomputable section
namespace Mosaic
open Cells Cell

abbrev Side := Cell × Cell × Bool
abbrev Rim := Cell × Bool
abbrev Tile := (Side × Side) × Rim × Rim
abbrev Rails := Int → Nat → Side
abbrev Boards := Int → Nat → Rim

def rim : Side := (blank,blank,false)
def edges {A : Type} (l : List A) :=
  l.flatMap fun a => [(a,false),(a,true)]
def stock (n : Nat) :=
  (Duet.pairs (edges (Duet.pairs (alphabet n)))).flatMap fun s =>
    (Duet.pairs (edges (alphabet n))).map fun t =>
      (((s.1.1.1,s.1.1.2,s.1.2),(s.2.1.1,s.2.1.2,s.2.2)),t)
def atSq (X : Rails) (Y : Boards) (i : Int) (j : Nat) : Tile :=
  ((X i j,X (i+1) j),Y i j,Y i (j+1))
structure Fits (n : Nat) (T : List Tile) (s : Tape) (w h : Nat)
    (l : Int) (X : Rails) (Y : Boards) : Prop where
  tall : 0 < h
  left : l ≤ -1
  right : (n : Int) < l+w
  ends : ∀ j, j < h → X l j = rim ∧ X (l+w) j = rim
  foot : ∀ i, l ≤ i → i < l+w → Y i 0 = (s i,true)
  roof : ∀ i, l ≤ i → i < l+w → (Y i h).1 = blank
  use : ∀ i j, l ≤ i → i < l+w → j < h → atSq X Y i j ∈ T

def Possible (n : Nat) (T : List Tile) (s : Tape) (w : Nat) :=
  ∃ h l X Y, Fits n T s w h l X Y
def First (n : Nat) (T : List Tile) (s : Tape) (w : Nat) :=
  T ∈ words (stock n) (stock n).length ∧ Cells.Limited (sites n) (alphabet n) s ∧
  Possible n T s w ∧ ∀ v, Possible n T s v → w ≤ v
def width (n : Nat) := peak (fun w => ∃ T s, First n T s w)

end Mosaic

def thirtyFirstEntry := Mosaic.width thirtiethEntry

namespace Mosaic
open Cells Cell

theorem attained {n} (e : ∃ T s w, First n T s w) :
    Peak (fun w => ∃ T s, First n T s w) (width n) := by
  obtain ⟨Z,r⟩ := tables (sites n) (alphabet n)
  let L := (words (stock n) (stock n).length).flatMap (fun T => Z.map (Prod.mk T))
  obtain ⟨b,u⟩ := Machine.boundOn L (fun p w => First n p.1 p.2 w)
    (fun _ _ _ a b => Nat.le_antisymm (a.2.2.2 _ b.2.2.1) (b.2.2.2 _ a.2.2.1))
  obtain ⟨T,s,w,h⟩ := e
  apply hasPeak (b:=b) _ ⟨w,T,s,h⟩
  rintro k ⟨D,t,m⟩
  exact u _ (List.mem_flatMap.mpr ⟨_,m.1,List.mem_map.mpr ⟨_,r t m.2.1,rfl⟩⟩) _ m

def bit (b : Bool) : Nat := if b then 1 else 0
def Accept (R : Rule) (p : Tile) : Prop :=
  let ((a,b,r),(c,d,t)) := p.1
  b = c ∧ b = p.2.1.1 ∧ R (a,b,d) = p.2.2.1 ∧
  bit r + bit p.2.1.2 = bit t + 2 * bit p.2.2.2

open Classical
def tiles (n : Nat) (R : Rule) := (stock n).filter (fun p => decide (Accept R p))

theorem legal (n : Nat) (R) : tiles n R ∈ words (stock n) (stock n).length :=
  wordsMem (List.length_filter_le _ _) (fun _ h => (List.mem_filter.mp h).1)

theorem forced {n R p} (h : p ∈ tiles n R) : Accept R p :=
  of_decide_eq_true (List.mem_filter.mp h).2

end Mosaic

end
end TreeColors
