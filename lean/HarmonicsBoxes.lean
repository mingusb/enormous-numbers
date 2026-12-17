import HarmonicsBase

/-! Synchronous inputs and outputs of a filter bank.
A wire can carry data, a space of data or a map between two wires. -/
namespace Harmonics
open Classical
noncomputable section

abbrev Point.{u} := (A : Type u) × A

/-- A plug with a freely chosen carrier is interpreted uniformly. -/
inductive Jack where
  | unit | flag | bit | time | free
  | domain | small | family | member | space | point
  | tensor (a b : Jack)
  | bus (a : Jack)
  | map (a b : Jack)
deriving DecidableEq

open Jack

def port (Y : Type 2) : Jack → Type 3
  | .unit => ULift.{3} Unit
  | .flag => ULift.{3} Prop
  | .bit => ULift.{3} Bool
  | .time => ULift.{3} Nat
  | .free => ULift.{3} Y
  | .domain => ULift.{3} Type
  | .small => ULift.{3} Point.{0}
  | .family => ULift.{3} (Type 1)
  | .member => ULift.{3} Point.{1}
  | .space => Type 2
  | .point => Point.{2}
  | .tensor a b => port Y a × port Y b
  | .bus a => List (port Y a)
  | .map a b => port Y a → port Y b

abbrev Link (a b : Jack) := ∀ Y : Type 2, port Y a → port Y b

structure Box where
  src : Jack
  dst : Jack
  act : Link src dst

def pin (d : Jack) (v : ∀ Y, port Y d) : Box := ⟨.unit,d,fun Y _ => v Y⟩

def bases : List Jack :=
  [.unit,.flag,.bit,.time,.free,.domain,.small,.family,.member,.space,.point]

def first (a b : Jack) : Box := ⟨tensor a b,a,fun _ v => v.1⟩
def second (a b : Jack) : Box := ⟨tensor a b,b,fun _ v => v.2⟩
def plug (a b : Jack) : Box := ⟨tensor (.map a b) a,b,fun _ v => v.1 v.2⟩

def direct (a : Jack) : Box := ⟨a,a,fun _ x => x⟩
def erase (a : Jack) : Box := ⟨a,.unit,fun _ _ => ULift.up ()⟩
def equal (a : Jack) : Box := ⟨tensor a a,.flag,fun _ x => ULift.up (x.1 = x.2)⟩
def clear (a : Jack) : Box := pin (bus a) fun _ => []
def lead (a : Jack) : Box := ⟨tensor a (bus a),bus a,fun _ x => x.1 :: x.2⟩

def fitting : Jack → List Box
  | .map a b => [plug a b]
  | .tensor a b => [first a b,second a b]
  | _ => []

def common (s : List Jack) :=
  s.flatMap fun a => [direct a,erase a,equal a,clear a,lead a] ++
    (fitting a ++ s.flatMap fun b => [first a b,second a b,plug a b,direct (.map a b)])

end
end Harmonics
