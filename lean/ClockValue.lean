import ClockStock
import DovetailCompiler

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

/-! Translate wires only where they deliver a typed answer. This avoids
putting the old machine or even its representation of a cell into a clock. -/
variable {I : Type 17} {s : I → Layout} {m n : Nat} {r : I → Cell}

structure Carries (s : I → Layout) (r : I → Cell) (n : Nat) : Prop where
  low : ∀ {A : Type} {f : I → A}, (∀ i, r i = Cell.low (f i)) →
    Live.{16,1,_} palette s f n
  high : ∀ {A : Type 9} {f : I → A}, (∀ i, r i = Cell.high (f i)) →
    Live.{16,10,_} palette s f n

theorem Carries.up (h : Carries s r m) (e : m ≤ n) : Carries s r n :=
  ⟨fun a => (h.low a).up e,fun b => (h.high b).up e⟩

theorem impossible (h : ¬ Nonempty I) : Carries s r n := by
  constructor <;> intro A f _ <;>
    exact ⟨tip,hold (m:=0) List.mem_cons_self (Nat.zero_le _),
      fun i => False.elim (h ⟨i⟩)⟩

theorem type0 {A B : Type} {x : A} {y : B} (h : Cell.low x = Cell.low y) :
    A = B := by cases h; rfl

theorem type9 {A B : Type 9} {x : A} {y : B} (h : Cell.high x = Cell.high y) :
    A = B := by cases h; rfl

theorem carries0 {A : Type} {f : I → A} (h : Live.{16,1,_} palette s f n) :
    Carries s (fun i => .low (f i)) n := by
  by_cases ex : Nonempty I
  · obtain ⟨i⟩ := ex
    constructor
    · intro B g e
      obtain rfl := type0 (e i)
      exact h.snap fun j => small.inj (e j)
    · intro B g e
      have := e i
      contradiction
  · exact impossible ex

theorem carries9 {A : Type 9} {f : I → A} (h : Live.{16,10,_} palette s f n) :
    Carries s (fun i => .high (f i)) n := by
  by_cases ex : Nonempty I
  · obtain ⟨i⟩ := ex
    constructor
    · intro B g e
      have := e i
      contradiction
    · intro B g e
      obtain rfl := type9 (e i)
      exact h.snap fun j => large.inj (e j)
  · exact impossible ex

theorem onSuccess (h : ∀ (_ : ∀ i, r i ≠ .dead), Carries s r n) :
    Carries s r n := by
  constructor
  · intro A f e
    exact (h fun i => by rw [e]; intro j; contradiction).low e
  · intro A f e
    exact (h fun i => by rw [e]; intro j; contradiction).high e

theorem noSignal : Carries s (fun _ => .dead) n :=
  onSuccess fun h => impossible (by rintro ⟨i⟩; exact h i rfl)

end
end ReturnLaw.Transfer
