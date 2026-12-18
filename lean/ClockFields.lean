import Init

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

/-- A wire carries a value along with its type, or has no signal. -/
inductive Field.{i} where
  | dark
  | lit {A : Type i} (value : A)

abbrev Signal.{i} := List Field.{i} → Field.{i}
abbrev Gate.{i} := Signal.{i} → Signal.{i} → Signal.{i} → Signal.{i} → Signal.{i}

def light.{i,j} {X : Sort j} (x : X) : Field.{max i j} :=
  .lit (ULift.up.{i} (PLift.up x))

def detect.{i,j} (X : Sort j) (y : Field.{max i j})
    (on : X → Field.{max i j}) : Field.{max i j} :=
  if h : ∃ x : X, light.{i,j} x = y then on (choose h) else .dark

def fieldOf.{i,j,k} (X : Sort j) (Y : Signal.{max i j (k+1)})
    (s : List Field.{max i j (k+1)})
    (on : (X → Sort k) → Field.{max i j (k+1)}) : Field.{max i j (k+1)} :=
  if h : ∃ B : X → Sort k, ∀ a, light.{max i j (k+1),k+1} (B a) =
      Y (light.{max i j (k+1),j} a :: s) then on (choose h) else .dark

def window.{i,j,k} (x y : Signal.{max i (j+1) (k+1) ((imax j k)+1)})
    (s : List Field.{max i (j+1) (k+1) ((imax j k)+1)})
    (on : (X : Sort j) → (X → Sort k) → Field.{max i (j+1) (k+1) ((imax j k)+1)}) :=
  detect.{max i (j+1) (k+1) ((imax j k)+1),j+1} (Sort j) (x s) fun X =>
    fieldOf.{max i (j+1) (k+1) ((imax j k)+1),j,k} X y s (on X)

-- Domain and codomain levels select gates even when the field level is fixed.
set_option linter.checkUnivs false

def prodGate.{i,j,k} : Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y _ _ s => window.{i,j,k} x y s fun X Y =>
    light.{max i (j+1) (k+1) ((imax j k)+1),_} ((a : X) → Y a)

def fnGate.{i,j,k} : Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y b _ s => window.{i,j,k} x y s fun X Y =>
    if h : ∃ f : (a : X) → Y a, ∀ a, light.{max i (j+1) (k+1) ((imax j k)+1),k} (f a) =
        b (light.{max i (j+1) (k+1) ((imax j k)+1),j} a :: s)
    then light.{max i (j+1) (k+1) ((imax j k)+1),_} (choose h) else .dark

def feedGate.{i,j,k} : Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y f t s => window.{i,j,k} x y s fun X Y =>
    detect.{max i (j+1) (k+1) ((imax j k)+1),_} ((a : X) → Y a) (f s) fun g =>
    detect.{max i (j+1) (k+1) ((imax j k)+1),j} X (t s) fun a =>
    light.{max i (j+1) (k+1) ((imax j k)+1),k} (g a)

end
end ReturnLaw.Clock
