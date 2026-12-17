import CaucusPaths

/-! Eligibility is tested against a single form. A form has two
identifiers, a numerical account and a page in each of four universes.
Fields include the type as well as the value of each observation. -/
namespace Caucus
open Classical
noncomputable section

structure Page.{i} where
  owner : Gift.{i}
  other : Gift.{i}
  target : Type i
  send : owner.1 → target
  archive : List owner.1
  keys : Bool → Type i

structure Form where
  name : Bool → Dossier
  balance : Bool → Nat
  a : Page.{0}
  b : Page.{1}
  c : Page.{2}
  d : Page.{3}

abbrev Field := Form → Dossier

def column.{i} (z : Page.{i}) : List Gift.{i} :=
  [z.owner,z.other,gift (z.send z.owner.2),gift z.send,gift (z.owner.2,z.other.2),
    gift (fun _ : z.owner.1 => z.owner.2),gift z.archive,gift (z.owner.2::z.archive),
    gift ([] : List (z.keys false)),gift ([] : List (z.keys true))]

def row.{i} (v : Page.{i}) : List (Type i) :=
  let a := v.keys false
  let b := v.keys true
  [a,b,List a,List b,a → b,b → a,a × b,b × a,v.owner.1,v.other.1,v.target]

def lens {A : Type u} (read : A → List Dossier) (atMost : Nat) (k : Form → A) : List Field :=
  (List.range atMost).map fun pos z => ((read (k z))[pos]?).getD (mark 0)

def printed.{i} (id : Gift.{i} → Dossier) (ty : Type i → Dossier)
    (tag : Gift.{i} → Dossier) (v : Page.{i}) : List Dossier :=
  (column v).map id ++ (row v).map ty ++ (column v).map tag

def printHigh.{i,j} (id : Gift.{max i j} → Dossier) (ty : Type (max i j) → Dossier)
    (v : Page.{i}) : List Dossier :=
  (column v).map (fun x => id (gift (ULift.up.{j} x.2))) ++
    (row v).map (fun a => ty (ULift.{j} a))

def aType (A : Type) := next (gift A)
def bType (A : Type 1) := high (gift A)
def cType (A : Type 2) := top (gift A)
def dType (A : Type 3) := apex A

def catalogA :=
  lens (printed base aType (fun x => next (gift x))) 31 Form.a ++
  lens (printHigh.{0,0} base aType) 21 Form.a ++
  lens (printHigh.{0,1} next bType) 21 Form.a ++
  lens (printHigh.{0,2} high cType) 21 Form.a ++
  lens (printHigh.{0,3} top dType) 21 Form.a

def catalogB :=
  lens (printed next bType (fun x => high (gift x))) 31 Form.b ++
  lens (printHigh.{1,1} next bType) 21 Form.b ++
  lens (printHigh.{1,2} high cType) 21 Form.b ++
  lens (printHigh.{1,3} top dType) 21 Form.b

def catalogC :=
  lens (printed high cType (fun x => top (gift x))) 31 Form.c ++
  lens (printHigh.{2,2} high cType) 21 Form.c ++
  lens (printHigh.{2,3} top dType) 21 Form.c

def catalogD :=
  lens (printed top dType apex) 31 Form.d ++
  lens (printHigh.{3,3} top dType) 21 Form.d

def account (x : Form) : List Dossier :=
  let m := x.balance false
  let n := x.balance true
  [x.name false,x.name true] ++ [m,n,m+n,m*n,m-n,n-m,m+1,n+1,m^n,n^m].map mark

def publicFields : List Dossier :=
  [mark 0,mark 1,base (gift True),base (gift False),base (gift true),base (gift false),
   base (gift ()),aType Unit,aType Bool,aType Prop,aType Nat,
   bType Type,cType (Type 1),dType (Type 2),bType Gift.{0},cType Gift.{1},dType Gift.{2}]

def fields := lens account 12 (fun x => x) ++ publicFields.map (fun x _ => x) ++
  catalogA ++ catalogB ++ catalogC ++ catalogD

end
end Caucus
