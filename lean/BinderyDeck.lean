import BinderySheets

namespace Bindery
open Classical
noncomputable section

/-- Change the universe of an observation. -/
def view.{i,j} (a : Sample.{i} → Spin) (b : Type i → Spin)
    (c : Sample.{max i j} → Spin) (d : Type (max i j) → Spin) :=
  sheet (A:=Sample.{i}) [a, fun x => c (unitOf (ULift.up.{j} x.2))] ++
  sheet (A:=Type i) [b, fun A => d (ULift.{j} A)]

def tag0 (A : Type) := spot1 (unitOf A)
def tag1 (A : Type 1) := spot2 (unitOf A)
def tag2 (A : Type 2) := spot3 (unitOf A)
def tag3 (A : Type 3) := top A

def level0 := readings spot0 tag0 (fun x => spot1 (unitOf x)) ++
  view.{0,0} spot0 tag0 spot0 tag0 ++
  view.{0,1} spot0 tag0 spot1 tag1 ++
  view.{0,2} spot0 tag0 spot2 tag2 ++
  view.{0,3} spot0 tag0 spot3 tag3

def level1 := readings spot1 tag1 (fun x => spot2 (unitOf x)) ++
  view.{1,1} spot1 tag1 spot1 tag1 ++
  view.{1,2} spot1 tag1 spot2 tag2 ++
  view.{1,3} spot1 tag1 spot3 tag3

def level2 := readings spot2 tag2 (fun x => spot3 (unitOf x)) ++
  view.{2,2} spot2 tag2 spot2 tag2 ++ view.{2,3} spot2 tag2 spot3 tag3

def level3 := readings spot3 tag3 top ++ view.{3,3} spot3 tag3 spot3 tag3

def one : Energy := fun _ => 1
def seed := one :: (scales ++ level0 ++ level1 ++ level2 ++ level3)

def depth := 2 ^ seed.length
def catalogues := (nest seed depth).map fun p n => p (fun _ => file n) = 0

def total := minimum catalogues

end
end Bindery
