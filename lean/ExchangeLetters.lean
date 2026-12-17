import ExchangeNet

/-! Every address can host a letter with a typed enclosure and any
finite number of attachments. Attaching a letter changes no other field. -/

namespace Exchanges
open Classical
noncomputable section

abbrev Item.{i} := (A : Type i) × A

inductive Letter where
  | send (stamp : Nat) (content : Item.{4}) (enclosures : List Letter)

def plain (n : Nat) (a : Item.{4}) := Letter.send n a []

def attach (x : Letter) : Letter → Letter
  | .send n a mail => .send n a (x::mail)

def jot.{i} {A : Type i} (a : A) : Item.{i} := ⟨A,a⟩

def lo (p : Item.{0}) := plain 0 (jot (ULift.up.{4} p))
def mid (p : Item.{1}) := plain 1 (jot (ULift.up.{4} p))
def high (p : Item.{2}) := plain 2 (jot (ULift.up.{4} p))
def top (p : Item.{3}) := plain 3 (jot (ULift.up.{4} p))
def last (p : Item.{4}) := plain 4 p

def address (n : Nat) := lo (jot n)

structure Parcel.{i} where
  contents : Item.{i}
  history : List contents.1
  output : Type i
  reader : contents.1 → output
  spare : Type i

structure Drawer where
  id : Letter
  credit : Nat
  first : Parcel.{0}
  second : Parcel.{1}
  third : Parcel.{2}
  fourth : Parcel.{3}

abbrev Tray := Bool → Drawer
abbrev Slot := Fin 20

structure Office where
  slot : Slot → Letter
  tray : Tray

def dummy.{i} : Parcel.{i} :=
  ⟨⟨ULift.{i} Nat,ULift.up 0⟩,[],ULift.{i} Nat,id,ULift.{i} Nat⟩

def start (i : Nat) : Office :=
  ⟨fun _ => address i,fun _ => ⟨address 0,0,dummy,dummy,dummy,dummy⟩⟩
end
end Exchanges
