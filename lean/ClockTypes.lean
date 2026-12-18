import ClockAdditions

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

def Prepared0 (xs : List Type) (n : Nat) :=
  ∀ A ∈ xs, Known.{16,2} palette A n

def Prepared9 (xs : List (Type 9)) (n : Nat) :=
  ∀ A ∈ xs, Known.{16,11} palette A n

theorem typeCons0 {A xs n} (p : Known.{16,2} palette A n) (q : Prepared0 xs n) :
    Prepared0 (A::xs) n := by
  intro B h
  rcases List.mem_cons.mp h with rfl|h
  · exact p
  · exact q B h

theorem typeCons9 {A xs n} (p : Known.{16,11} palette A n) (q : Prepared9 xs n) :
    Prepared9 (A::xs) n := by
  intro B h
  rcases List.mem_cons.mp h with rfl|h
  · exact p
  · exact q B h

theorem nil0 {n : Nat} : Prepared0 [] n := by intro _ h; cases h
theorem nil9 {n : Nat} : Prepared9 [] n := by intro _ h; cases h

variable {r : Nat}

theorem takeOne {o : Op} {l : List Op} (a : Safe r o) (b : Checked r l) : Checked r (o::l) := by
  intro z h
  rcases List.mem_cons.mp h with rfl|h
  · exact a
  · exact b z h

theorem noCards : Checked r [] := by intro _ h; cases h

theorem joinSets {l q : List Op} (a : Checked r l) (b : Checked r q) : Checked r (l ++ q) :=
  by
    intro z h
    rcases List.mem_append.mp h with ha|hb
    · exact a z ha
    · exact b z hb

theorem multiple {X : Type u} {l : List X} {f : X → List Op} (h : ∀ x ∈ l, Checked r (f x)) :
    Checked r (l.flatMap f) := by
  intro z hz
  obtain ⟨x,hx,r⟩ := List.mem_flatMap.mp hz
  exact h x hx z r

end
end ReturnLaw.Transfer
