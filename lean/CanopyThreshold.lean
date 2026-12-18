import CanopySignals

/-! There is no fixed window size. From one active channel,
each pass uses the full return of its predecessor as the new
width. There is one round per Boolean function on the window. -/

namespace Canopy
noncomputable section

def window (w : Nat) := List.range w
def duration (w : Nat) := 2 ^ (2 ^ w)

abbrev Tap := Sensor UnitPort Message

def test (i j k : Nat) (f : Tap) : Gauge Site :=
  fun x y => x.channel i = f (y.circuit j) (y.circuit k)

def inputs (w i j : Nat) : Panel Site :=
  [fun x y => x.channel i = y.channel j,
   fun x y => x.circuit i = y.circuit j,
   fun x _ => x.circuit i = rest] ++
  (window w).flatMap fun k =>
    (fun x y => x.channel i = tie (y.channel j) (y.channel k)) ::
      panelSensors.flatten.map (test i j k)

def instruments (w : Nat) : Panel Site :=
  (window w).flatMap fun i => (window w).flatMap (inputs w i)

def spectrum (w : Nat) := tapes (survey (instruments w) (duration w)) station

def fuel : Scale
  | 0 => 1
  | k+1 =>
    let w := fuel k
    prime (spectrum w) w

end
end Canopy
