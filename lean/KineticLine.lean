import KineticFields

/-! An exclusion process with feedback. Wires lie on a line. At an
occupied site each of its lamps may independently be lit or dark.
Adjacent sites cannot both be occupied. The total number of configurations
sets the electrical feedback entering the next layer. -/
namespace Kinetic
open Classical
noncomputable section

def tokens (s : Signal) :=
  port fun w => ∃ (A : Type) (a : A), tag A = s ∧ token A a = w
def numbers := bank (fun i : ULift.{1} Nat => digit i.down)
def labels := bank (fun A : Type => tag A)

abbrev Channel := Signal → Signal
abbrev Line := List Channel

def inverter (f : Channel) : Channel :=
  fun x => flag (¬ on (f x))

def collect (f : Channel) : Channel :=
  fun x => port (fun y => on (f (pair x y)))

def parallel (f g : Channel) : Channel :=
  fun x => tensor (fun y => g (pair x y)) (f x)

def contact (f g : Channel) : Channel :=
  fun x => pair (f x) (g x)

def through (f g : Channel) : Channel :=
  fun x => f (g x)

def compareAt (f g : Channel) : Channel :=
  fun x => flag (f x = g x)

def inside (f g : Channel) : Channel :=
  fun x => flag (has (f x) (g x))

def decodeAt (f g : Channel) : Channel :=
  fun x => look (f x) (g x)

def isolate (f : Channel) : Channel :=
  fun x => takeOne (has (f x))

def step (x : Signal) := digit (value x + 1)

def starts : Line :=
  [id,left,right,step,tokens,fun _ => digit 0,fun _ => numbers,fun _ => labels]

def unary : List (Channel → Channel) :=
  [inverter,collect,isolate]

def binary : List (Channel → Channel → Channel) :=
  [contact,through,parallel,compareAt,inside,decodeAt]

def lamps (f : Channel) := value (f (digit 0))
def active (f : Channel) := 2 ^ lamps f

def total : Line → Nat
  | [] => 1
  | f :: l => total l + active f * total l.tail
termination_by l => l.length
decreasing_by all_goals simp <;> omega

def spawn (l : Line) : Line :=
  (fun _ => digit (total l)) :: l ++
  unary.flatMap (fun u => l.map u) ++
  binary.flatMap (fun b => l.flatMap (fun f => l.map (b f)))

def row : Nat → Line
  | 0 => starts
  | n+1 => spawn (row n)

def heat (t : Nat) := total (row t)

/-- Generations run on a clock driven by the line's own configuration count. -/
def pulse : Nat → Nat
  | 0 => 0
  | k+1 => heat (pulse k)

def capacitor : Nat := pulse 64

end
end Kinetic
