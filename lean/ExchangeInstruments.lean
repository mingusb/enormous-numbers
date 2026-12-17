import ExchangeLetters

/-! The two drawers are interchangeable. Every lens can aim at
any ordered pair, including two views of the same drawer. -/

namespace Exchanges
open Classical
noncomputable section

abbrev Lens := Tray → Letter

def sides := [false,true]

def amounts (x y : Nat) :=
  [x,y,0,x+y,x*y,x/y,x%y,x-y,x^y,x+1,1,x+y+1,x*y+1]

def labels (s t : Drawer) :=
  [s.id,attach s.id t.id,t.id] ++ (amounts s.credit t.credit).map address

def fixed : List Letter :=
  [lo (jot True),lo (jot False),lo (jot true),lo (jot false),lo (jot ()),
   mid (jot Unit),mid (jot Bool),mid (jot Prop),mid (jot Nat),mid (jot Int),
   high (jot Item.{0}),top (jot Item.{1}),last (jot Item.{2}),
   high (jot Type),top (jot (Type 1)),last (jot (Type 2))]

def contents.{i} (p q : Parcel.{i}) : List Item.{i} :=
  let x := p.contents.2
  let y := q.contents.2
  let z := p.reader x
  [p.contents,jot p.history,jot (x::p.history),jot p.reader,jot z,
   jot (x,y),jot (z,y),jot (fun _ : p.contents.1 => x),
   jot ([] : List p.spare),jot (x,p.history),jot (z,q.reader y),jot (x,z)]

def shapes.{i} (p q : Parcel.{i}) : List (Type i) :=
  let a := p.contents.1
  let b := p.spare
  [a,b,p.output,a × b,List a,List b,b × q.spare,b → q.spare,a → q.output,b → a]

def survey.{i} (f : Item.{i} → Letter) (g : Item.{i+1} → Letter)
    (p q : Parcel.{i}) :=
  (shapes p q).map (fun a => g (jot a)) ++
  (contents p q).flatMap (fun a => [f a,g (jot a)])

def upstairs.{i,j} (f : Item.{max i j} → Letter) (g : Item.{max i j+1} → Letter)
    (p q : Parcel.{i}) :=
  (contents p q).map (fun x => f (jot (ULift.up.{j} x.2))) ++
  (shapes p q).map (fun a => g (jot (ULift.{j} a)))

def scans (r : Drawer → Drawer → List Letter) (width : Nat) : List Lens :=
  sides.flatMap fun b => sides.flatMap fun c =>
    (List.range width).map fun i tray => ((r (tray b) (tray c))[i]?).getD (address 0)

def sectionView.{i} (slot : Drawer → Parcel.{i}) (cmd : Parcel.{i} → Parcel.{i} → List Letter) (n) :=
  scans (fun x y => cmd (slot x) (slot y)) n

def lenses :=
  fixed.map (fun p _ => p) ++ scans labels 16 ++
  sectionView Drawer.first (survey lo mid) 34 ++
  sectionView Drawer.second (survey mid high) 34 ++
  sectionView Drawer.third (survey high top) 34 ++
  sectionView Drawer.fourth (survey top last) 34 ++
  sectionView Drawer.first (upstairs.{0,0} lo mid) 22 ++
  sectionView Drawer.first (upstairs.{0,1} mid high) 22 ++
  sectionView Drawer.second (upstairs.{1,1} mid high) 22 ++
  sectionView Drawer.first (upstairs.{0,2} high top) 22 ++
  sectionView Drawer.second (upstairs.{1,2} high top) 22 ++
  sectionView Drawer.third (upstairs.{2,2} high top) 22 ++
  sectionView Drawer.first (upstairs.{0,3} top last) 22 ++
  sectionView Drawer.second (upstairs.{1,3} top last) 22 ++
  sectionView Drawer.third (upstairs.{2,3} top last) 22 ++
  sectionView Drawer.fourth (upstairs.{3,3} top last) 22
end
end Exchanges
