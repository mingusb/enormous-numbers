import ExchangeSim

/-! In a front view the first letter gives the observer's address.
In a rear view the other seventeen slots give a second address. -/

namespace Exchanges
open Classical
noncomputable section

open Parity (Port Point natKey realize left pull)
open Caucus (group mark)
attribute [local irreducible] rounds lenses checks Parity.depth Caucus.rounds Tickets.height

def view (x : Office) := pull left (showAt front x)
def linked (g : Locks.Gate) (p : Point) :=
  Caucus.equal (pull left p) ∧ Caucus.affirm g (pull left p)

theorem circuit {g} (v : Spectrum.binary g) : Parity.pool Parity.depth (linked g) := by
  have p := Parity.ballot ((Caucus.matching v).later
    (Nat.le_trans (Nat.le_add_right _ 4) Caucus.room)) left Parity.lChart
  have t := Parity.ballot (Caucus.sameNumber.later (Nat.zero_le Caucus.rounds)) left Parity.lChart
  exact (t.times p).raise (Nat.le_trans (Nat.le_succ _) Parity.room)

theorem frontSlot {x : Office} {i} (h : x.slot 0 = address i) : view x none = mark i := by
  change realize (send (x.slot 0)) = _
  rw [h,parcelKey]
  rfl

theorem rearSlot {x : Office} {j} (a : ∀ i, (showAt rear x).1 i = natKey j) :
    ∀ b, view x (group b) = mark j := by
  intro b
  have u (i) : realize ((showAt rear x).1 i) = mark j := by rw [a];rfl
  rcases b with ⟨(_|_),(_|_)⟩
  · exact u 0
  · exact u 1
  · exact u 2
  exact u 3

theorem zeroAt {p : Point} (i : Nat) : (locate rear (start i) p).slot 0 = address i := by
  have e : ¬∃ j, rear j = 0 := by
    rintro ⟨j,h⟩
    exact Nat.succ_ne_zero _ (congrArg (fun k : Slot => k.val) h)
  simp [locate,e,start]

def opening := routes rear (List.finRange 17) true

theorem fixedZero {x y} (a : away opening x y) : x.slot 0 = y.slot 0 := by
  apply a.1
  intro w
  rcases List.mem_append.mp w with c|c
  · obtain ⟨j,_,e⟩ := List.mem_map.mp c
    exact Nat.succ_ne_zero _ (congrArg (fun k : Slot => k.val) (Option.some.inj e))
  simp at c

theorem sameRear {y : Office} {j} (a : ∀ b, view y (group b) = mark j)
    (d : ∀ k, y.slot (rear k) = y.slot (rear 0)) :
    (showAt rear y).1 = fun _ => natKey j := by
  funext i
  change send (y.slot (rear i)) = _
  rw [d]
  exact Parity.unique (a Tickets.Axis.north)

theorem getSlot {x : Office} {j} (a : ∀ k, (showAt rear x).1 k = natKey j) (k) :
    x.slot (rear k) = address j := by
  simpa [showAt] using congrArg post (a k)

end
end Exchanges
