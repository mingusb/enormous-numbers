import ClockInputs
import ColorDovetail

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

open Fusion Dot

/-! Expand the sparse eliminators into the four ordinary constructor cases. -/
def onPair (P : Dot → Sort u) (z : Dot)
    (yes : (x y : Dot) → P (.pair x y)) (no : (x : Dot) → P x) : P z :=
  Dot.casesOn (motive := P) z (no blank) (fun A => no (space A))
    (fun {_} a => no (point a)) yes

def onSpace (P : Dot → Sort u) (z : Dot)
    (yes : (A : Type 8) → P (.space A)) (no : (x : Dot) → P x) : P z :=
  Dot.casesOn (motive := P) z (no blank) yes
    (fun {_} a => no (point a)) (fun x y => no (pair x y))

def onValue (P : Dot → Sort u) (z : Dot)
    (yes : (A : Type 8) → (a : A) → P (.point a)) (no : (x : Dot) → P x) : P z :=
  Dot.casesOn (motive := P) z (no blank) (fun A => no (space A))
    (fun {A} a => yes A a) (fun x y => no (pair x y))

theorem onPairEq : onPair.{u} = Dovetail.Code.byPair.match_1.{u} := by
  funext p x f g; cases x <;> rfl
theorem onSpaceEq : onSpace.{u} = Dovetail.Code.bySpace.match_1.{u} := by
  funext p x f g; cases x <;> rfl
theorem onValueEq : onValue.{u} = Dovetail.Code.byValue.match_1.{u} := by
  funext p x f g; cases x <;> rfl

end
end ReturnLaw.Clock
