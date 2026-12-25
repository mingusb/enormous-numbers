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
