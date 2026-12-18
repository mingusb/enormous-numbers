import CanopyWalk

/-! Networks on a bank of wires with a lane at each finite type.
Every lane has countably many ports. A switch can forget one port
at any level. Its input may then be replaced by an arbitrary value
of the appropriate type, including an entire function. -/

namespace Canopy
open Classical
noncomputable section

def Lane : Nat → Type
  | 0 => Nat
  | n+1 => Lane n → Lane n

abbrev Frame := (d : Nat) → Nat → Lane d

def blank : (d : Nat) → Lane d
  | 0 => (0 : Nat)
  | d+1 => fun _ => blank d

def initial (p x y : Nat) : Frame
  | 0 => fun | 0 => p | 1 => x | 2 => y | _ => (0 : Nat)
  | d+1 => fun _ => blank (d+1)

def setPort (s : Frame) (d i : Nat) (v : Lane d) : Frame :=
  fun k j => if h : d = k then if j = i then h ▸ v else s k j else s k j

abbrev natWire (s : Frame) (i : Nat) : Nat := s 0 i

inductive Net where
  | equal (d i j : Nat)
  | apply (d f i j : Nat)
  | after (i j : Nat)
  | sum (i j k : Nat)
  | product (i j k : Nat)
  | probe (i j : Nat)
  | deny (p q : Net)
  | hide (d i : Nat) (p : Net)
  | access (d i j k : Nat) (p : Net)

def signal (u : Scale) : Net → Frame → Prop
  | .equal d i j, s => s d i = s d j
  | .apply d f i j, s => s (d+1) f (s d i) = s d j
  | .after i j, s => natWire s i + 1 = natWire s j
  | .sum i j k, s => natWire s i + natWire s j = natWire s k
  | .product i j k, s => natWire s i * natWire s j = natWire s k
  | .probe i j, s => u (natWire s i) = natWire s j
  | .deny p q, s => ¬ (signal u p s ∧ signal u q s)
  | .hide d i p, s => ∃ v, signal u p (setPort s d i v)
  | .access d i j k p, s =>
      Acc (fun y x => signal u p (setPort (setPort s d i x) d j y)) (s d k)

abbrev Edge := Nat → Nat → Prop

def edges (u : Scale) (q : Net) (p : Nat) : Edge :=
  fun y x => signal u q (initial p x y)

end
end Canopy
