import ClockFields

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

def constant.{i,j} {A : Sort j} (a : A) : Signal.{max i j} := fun _ => light.{i,j} a

def tip.{i} : Signal.{i} := fun e => e.headD .dark
def advance.{i} : Gate.{i} := fun p _ _ _ e => p e.tail

structure Kit.{i} where
  seeds : List Signal.{i}
  gates : List Gate.{i}

/-- Every ordered choice of four inputs receives a distinct place. -/
def cross (gs : List Gate.{u}) (xs : List Signal.{u}) : List Signal.{u} :=
  gs.flatMap fun g => xs.flatMap fun a => xs.flatMap fun b =>
    xs.flatMap fun c => xs.map fun d => g a b c d

def network (K : Kit.{u}) : Nat → List Signal.{u}
  | 0 => tip :: K.seeds
  | k+1 => let xs := network K k
           xs ++ cross (advance :: K.gates) xs

def duration.{i} (f : Signal.{i+1}) : Nat :=
  if h : ∃ n : Nat, light.{i+1,1} n = f [] then choose h else 0

def lengths.{i} (K : Kit.{i+1}) (n : Nat) := (network K n).map duration

end
end ReturnLaw.Clock
