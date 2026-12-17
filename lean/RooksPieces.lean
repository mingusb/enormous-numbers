import RooksPlacement

/-! A card names a space or exhibits an element of a space.
The same rules are available at four size levels. -/
namespace Rooks
open Classical
noncomputable section

universe u v
abbrev Parcel.{l} := (A : Type l) × A

inductive Card where
  | low (x : Parcel.{0})
  | mid (x : Parcel.{1})
  | high (x : Parcel.{2})
  | top (x : Parcel.{3})
  | sky (A : Type 3)

structure Size.{l} where
  name : Type l → Card
  showAt : Parcel.{l} → Card

abbrev Size.dot (s : Size.{u}) {A : Type u} (x : A) := s.showAt ⟨A,x⟩

def small : Size.{0} := ⟨fun A => .mid ⟨Type,A⟩,.low⟩
def middle : Size.{1} := ⟨fun A => .high ⟨Type 1,A⟩,.mid⟩
def large : Size.{2} := ⟨fun A => .top ⟨Type 2,A⟩,.high⟩
def upper : Size.{3} := ⟨Card.sky,.top⟩

abbrev Check := Card → Card → Card → Prop

def same : Check := fun x y _ => x = y
def fixedCard (c : Card) : Check := fun x _ _ => x = c
def advance : Check := fun x y _ => ∃ n : Nat, x = small.dot n ∧ y = small.dot (n+1)

def typed (s : Size.{u}) : Check := fun x y _ =>
  ∃ r, x = s.showAt r ∧ y = s.name r.1

def product (s : Size.{u}) : Check := fun x y z =>
  ∃ A B, x = s.name A ∧ y = s.name B ∧ z = s.name (A × B)

def coupling (s : Size.{u}) : Check := fun x y z =>
  ∃ v w, x = s.showAt v ∧ y = s.showAt w ∧ z = s.dot (v.2,w.2)

def mappings (s : Size.{u}) : Check := fun x y z =>
  ∃ A B, x = s.name A ∧ y = s.name B ∧ z = s.name (A → B)

def evaluate (s : Size.{u}) : Check := fun x y z =>
  ∃ v w, y = s.showAt v ∧ z = s.showAt w ∧ ∃ f : v.1 → w.1, x = s.dot f ∧ f v.2 = w.2

def sequences (s : Size.{u}) : Check := fun x y _ =>
  ∃ A, x = s.name A ∧ y = s.name (List A)

def nilAt (s : Size.{u}) : Check := fun x y _ =>
  ∃ A, x = s.name A ∧ y = s.dot ([] : List A)

def insertAt (s : Size.{u}) : Check := fun x y z =>
  ∃ v, x = s.showAt v ∧ ∃ l : List v.1, y = s.dot l ∧ z = s.dot (v.2 :: l)

def collect (s : Size.{u}) (t : Size.{u+1}) : Check := fun x y _ =>
  ∃ v, x = s.showAt v ∧ y = t.dot v

def carryType (s : Size.{u}) (t : Size.{max u v}) : Check := fun x y _ =>
  ∃ A, x = s.name A ∧ y = t.name (ULift.{v} A)

def carryPoint (s : Size.{u}) (t : Size.{max u v}) : Check := fun x y _ =>
  ∃ r, x = s.showAt r ∧ y = t.dot (ULift.up.{v} r.2)

def tests (s : Size.{u}) :=
  [typed s,product s,coupling s,mappings s,evaluate s,sequences s,nilAt s,insertAt s]

def next (s : Size.{u}) (t : Size.{u+1}) :=
  [collect s t,fixedCard (t.name (Type u)),fixedCard (t.name Parcel.{u})]

def lifts.{i,j} (s : Size.{i}) (t : Size.{max i j}) :=
  [carryType.{i,j} s t,carryPoint.{i,j} s t]

def pieces :=
  [same,advance,fixedCard (small.name Nat),fixedCard (small.name Prop),
    fixedCard (small.name Bool),fixedCard (small.name Unit),fixedCard (small.dot (0 : Nat)),
    fixedCard (small.dot True),fixedCard (small.dot true),fixedCard (small.dot ())]

def checks := pieces ++ tests small ++ tests middle ++ tests large ++ tests upper ++
  next small middle ++ next middle large ++ next large upper ++
  lifts.{0,1} small middle ++ lifts.{0,2} small large ++ lifts.{0,3} small upper ++
  lifts.{1,2} middle large ++ lifts.{1,3} middle upper ++ lifts.{2,3} large upper

end
end Rooks
