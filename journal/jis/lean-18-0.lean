def fill (l : Line) (i : Nat) := l.map (fun t => t.getD i)
def width (s : Frame) := s.flatten.length
def spread : Frame → Word → Word
  | l::s,i::w => fill l i ++ spread s w
  | _,_ => []

def Tower (a : Nat) (f : Nat → Frame) :=
  (∀ i, Fit a (f i)) ∧ 0 < (f 0).length ∧ ∀ i, width (f i) < (f (i+1)).length
