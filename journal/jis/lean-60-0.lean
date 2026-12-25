abbrev Event := Rate → Prop
def sectionAt (P : Event) (a : Nat) : Event := fun x => P (fun i => match i with
  | 0 => a
  | j+1 => x j)
def openEvent (P : Event) := ∀ x, P x → ∃ k, ∀ y, Agree k x y → P y
inductive Plan (U : Collection) : Event → Type
  | done {P} (h : ∀ x, P x) : Plan U P
  | ask {P} (s : SetN) (u : U s) (child : ∀ a, s a → Plan U (sectionAt P a)) : Plan U P
def same (P : Event) (f : Rate) :=
  ∀ x y, Increases x → Increases y → (P (f ∘ x) ↔ P (f ∘ y))
