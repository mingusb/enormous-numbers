import ExchangeInstruments

/-! Colour refinement with counts truncated at two. A neighbour
changes either one slot or the entire tray. The old value can stay. -/

namespace Exchanges
open Classical
noncomputable section

abbrev Test := Office → Prop
abbrev Direction := Option Slot

def read (l : List Test) (s : Office) := l.filter (fun f => decide (f s))

def sublists : List Test → List (List Test)
  | [] => [[]]
  | a::l => sublists l ++ (sublists l).map (a :: ·)

def slots := List.finRange 20

def checks : List Test :=
  slots.flatMap fun i =>
    (lenses.map fun f s => s.slot i = f s.tray) ++
    (slots.flatMap fun j =>
      (fun s => s.slot i = s.slot j) ::
      (slots.map fun k s => s.slot i = attach (s.slot j) (s.slot k)))

def move (d : Direction) (x y : Office) :=
  (∀ i, some i ≠ d → x.slot i = y.slot i) ∧ (none ≠ d → x.tray = y.tray)

def hits (l : List Test) (c : List Test) (d : Direction) (s t : Office) :=
  move d s t ∧ read l t = c

def refine (l : List Test) : List Test :=
  l ++ (none :: slots.map some).flatMap fun d =>
    (sublists l).flatMap fun c =>
      [(fun s => ∃ t, hits l c d s t),
       (fun s => ∃ t u, t ≠ u ∧ hits l c d s t ∧ hits l c d s u)]

def tests : Nat → List Test
  | 0 => checks
  | n+1 => refine (tests n)

def hue (k : Nat) (s : Office) := read (tests k) s

/-- One round per Boolean function of eighteen bits. -/
def rounds := 2^(2^18)

def eligible (i : Nat) := ∃ m, ∀ j, hue rounds (start j) = hue rounds (start i) → j < m

def total := capacity eligible
end
end Exchanges
