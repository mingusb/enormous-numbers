import DovetailPlaces
import DovetailLocation

namespace Dovetail

/-- Zero-based decimal position for a job and a length-f word over
the alphabet 0,...,f-1. The position is read from the left, immediately
after the point. The word need not be a physically possible run. -/
def ticket (f : Nat) (p : Job) (s : List Nat) : Nat :=
  locate p * f^f + position (List.range f) s

def Label (w f : Nat) (p : Job) (s : List Nat) : Prop :=
  p.valid ∧ p.cost < w ∧ s.length = f ∧ ∀ a ∈ s, a < f

theorem findTicket {w f : Nat} {p : Job} {s : List Nat} (a : Label w f p s) :
    (pairs (roster w) (words (List.range f) f))[ticket f p s]? = some (p,s) := by
  obtain ⟨v,b,e,h⟩ := a
  have m := memRoster.mpr ⟨v,b⟩
  have l := slotAt m
  rw [fixedIndex v b,← location v] at l
  have r := findWord (letters:=List.range f) (s:=s)
    (fun i u => List.mem_range.mpr (h i u))
  rw [e] at r
  unfold pairs ticket
  refine inBlock (fun x => ?_) l ?_
  · rw [List.length_map,wordsLen,List.length_range]
  · rw [List.getElem?_map,r];rfl

theorem ticketUnique {w f : Nat} {p q : Job} {s t : List Nat}
    (a : Label w f p s) (b : Label w f q t)
    (e : ticket f p s = ticket f q t) : p = q ∧ s = t := by
  have l := findTicket a
  rw [e,findTicket b] at l
  exact Prod.mk.inj (Option.some.inj l.symm)

theorem ticketLimit {w : Nat} {p : Job} {s : List Nat}
    (a : Label w (finish w) p s) : ticket (finish w) p s < places w := by
  have x := (List.getElem?_eq_some_iff.mp (findTicket a)).choose
  rw [pairsLen,wordsLen,List.length_range,admittedCount] at x
  exact x

theorem ticketZero {w b : Nat} {p : Job} {s : List Nat}
    (d : 4 ≤ w) (h : b ≤ w) (a : Label w (finish w) p s) :
    (b * 10^(ticket (finish w) p s + 1) / record w) % 10 = 0 := by
  rw [(leadingPlaces d h (ticketLimit a)).2]

end Dovetail
