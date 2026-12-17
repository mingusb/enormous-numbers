import TicketsWords

/-! An inhibitory network on a four-dimensional grid. Each address
is a prefix word of typed symbols. A new lamp is lit when all lamps
in its input mask are dark, or when a line is completely dark. -/
namespace Tickets
open Classical
noncomputable section

abbrev Payload.{i} := (A : Type i) × A
abbrev Letter := Option (Nat × Payload.{4})

inductive completeWord : List Letter → Prop where
  | ink (a) : completeWord [some a]
  | paste {l r} : completeWord l → completeWord r → completeWord (none::(l++r))

abbrev Address := {w // completeWord w}
def ink (k : Nat) (x : Payload.{4}) : Address := ⟨[some (k,x)],.ink _⟩

def paste (l r : Address) : Address :=
  ⟨none::(l.val++r.val),.paste l.property r.property⟩

inductive Axis where
  | north | east | south | west
  deriving DecidableEq

def axes := [Axis.north,.east,.south,.west]

abbrev Cell := Axis → Address
abbrev Lamp := Cell → Prop

def along (i : Axis) (f : Lamp) : Lamp :=
  fun s => ∀ t : Cell, (∀ j, j ≠ i → t j = s j) → ¬ f t

def dark (l : List Lamp) : Lamp := fun s => ∀ f ∈ l, ¬ f s

def masks : List Lamp → List (List Lamp)
  | [] => [[]]
  | a::l => let m := masks l; m ++ m.map (List.cons a)

def wire (l : List Lamp) :=
  l ++ (masks l).map dark ++ axes.flatMap fun i => l.map (along i)

def layers (l : List Lamp) : Nat → List Lamp
  | 0 => l
  | n+1 => wire (layers l n)

abbrev Pattern (A : Type u) := A → Address

def starts {A : Type u} (u v : Pattern A) (i j : Axis) : Lamp :=
  fun s => ∃ t, s i = u t ∧ s j = v t

def panel {A : Type u} (l : List (Pattern A)) : List Lamp :=
  l.flatMap fun f => axes.flatMap fun i => axes.flatMap fun j =>
    l.map fun g => starts f g i j

end
end Tickets
