import LocksExchange

/-! Binary relations on trees with arbitrary typed values as leaves.
The primitive arrows describe the graph of an operation. Edges
between compound trees may be reversed or composed. -/
namespace Locks
open Classical
noncomputable section

universe u v
abbrev Val.{l} := (A : Type l) × A

inductive Object where
  | literal (level : Nat) (value : Val.{4})
  | pair (l r : Object)

abbrev Rel := Object → Object → Prop
abbrev put {A : Type u} (x : A) : Val.{u} := ⟨A,x⟩

def ground (v : Val.{0}) : Object := .literal 0 (put (ULift.up.{4} v))
def first (v : Val.{1}) : Object := .literal 1 (put (ULift.up.{4} v))
def second (v : Val.{2}) : Object := .literal 2 (put (ULift.up.{4} v))
def third (v : Val.{3}) : Object := .literal 3 (put (ULift.up.{4} v))
def fourth (v : Type 3) : Object := .literal 4 (put v)

def natural (i : Nat) := ground (put i)

def arc {A : Type u} (l r : A → Object) : Rel :=
  fun x y => ∃ i, x = l i ∧ y = r i

def both {A : Type u} {B : Type v} (l : A → Object) (r : B → Object)
    (f : A → B → Object) : Rel :=
  fun x y => ∃ i j, x = .pair (l i) (r j) ∧ y = f i j

def rules (data : Val.{u} → Object) (kind : Type u → Object) : List Rel :=
  [arc data (fun x => kind x.1),
   arc data (fun x => data (put (fun _ : x.1 => x.2))),
   arc kind (fun A => kind (List A)),
   arc kind (fun A => data (put ([] : List A))),
   both kind kind (fun A B => kind (A × B)),
   both kind kind (fun A B => kind (A → B)),
   both data data (fun x y => data (put (x.2,y.2))),
   fun x y => ∃ (v : Val.{u}) (l : List v.1),
     x = .pair (data v) (data (put l)) ∧ y = data (put (v.2::l)),
   fun x y => ∃ (v : Val.{u}) (A : Type u) (f : v.1 → A),
     x = .pair (data (put f)) (.pair (data v) (kind A)) ∧ y = data (put (f v.2))]

def shift.{i,j} (lo : Val.{i} → Object) (name : Type i → Object)
    (hi : Val.{max i j} → Object) (title : Type (max i j) → Object) :=
  [arc lo (fun x => hi (put (ULift.up.{j} x.2))),
   arc name (fun A => title (ULift.{j} A))]

def left : Rel := fun x y => ∃ z, x = .pair y z
def right : Rel := fun x y => ∃ z, x = .pair z y
def successor := arc natural (fun i => natural (i+1))
def weak : Rel := fun x y => ∃ i j, x = natural i ∧ y = natural j ∧ i ≤ j
def fixed (v : Object) : Rel := fun _ y => y = v

def base :=
  [Eq,left,right,successor,weak] ++
  [natural 0,ground (put True),ground (put true),ground (put ()),
   first (put Nat),first (put Prop),first (put Bool),first (put Unit),
   second (put Type),second (put Val.{0}),third (put (Type 1)),third (put Val.{1}),
   fourth (Type 2),fourth Val.{2}].map fixed ++
  [arc ground (fun v => first (put v)),arc first (fun v => second (put v)),
   arc second (fun v => third (put v)),arc third (fun v => .literal 4 (put v))]

def operations := base ++
  rules ground (fun A => first (put A)) ++ rules first (fun A => second (put A)) ++
  rules second (fun A => third (put A)) ++ rules third fourth ++
  shift.{0,0} ground (fun A => first (put A)) ground (fun A => first (put A)) ++
  shift.{1,1} first (fun A => second (put A)) first (fun A => second (put A)) ++
  shift.{2,2} second (fun A => third (put A)) second (fun A => third (put A)) ++
  shift.{3,3} third fourth third fourth ++
  shift.{0,1} ground (fun A => first (put A)) first (fun A => second (put A)) ++
  shift.{0,2} ground (fun A => first (put A)) second (fun A => third (put A)) ++
  shift.{0,3} ground (fun A => first (put A)) third fourth ++
  shift.{1,2} first (fun A => second (put A)) second (fun A => third (put A)) ++
  shift.{1,3} first (fun A => second (put A)) third fourth ++
  shift.{2,3} second (fun A => third (put A)) third fourth

end
end Locks
