import FlatTags

namespace FlatTables
open Classical Census Harmonics
noncomputable section

/-- The permitted pairs of tag and space form the least closed family. -/
def closed (M : Type 2) (Q : Tag → Type 2 → Prop) :=
  Q [0] M ∧ Q [1] (embed 0).1 ∧ Q [2] (embed True).1 ∧
  (∀ i : Type, Q [3] (embedOne i).1) ∧
  (∀ i : Point.{0}, Q [4] (embedOne i).1) ∧
  (∀ i : Type 1, Q [5] (embedTwo i).1) ∧
  (∀ i : Point.{1}, Q [6] (embedTwo i).1) ∧
  (∀ t A, Q t A → Q (many t) (List A)) ∧
  (∀ t A u B, Q t A → Q u B → Q (hom t u) (A → B))

def admissible (M : Type 2) (v : Letter) :=
  ∀ Q, closed M Q → Q v.1 v.2.1

def good (M : Type 2) (l : Row) :=
  ∀ v, v ∈ l → admissible M v

theorem exactTypes (M) : closed M (fun t V => ∃ a, tag a = t ∧ Space M a = V) := by
  refine ⟨⟨.point,rfl,rfl⟩,⟨.number,rfl,rfl⟩,⟨.truth,rfl,rfl⟩,fun _ => ⟨.family,rfl,rfl⟩,
    fun _ => ⟨.element,rfl,rfl⟩,fun _ => ⟨.classOf,rfl,rfl⟩,fun _ => ⟨.member,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨a,rfl,rfl⟩
    exact ⟨.series a,rfl,rfl⟩
  rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
  exact ⟨.arrow a b,rfl,rfl⟩

theorem hasShape {M Q} (g : closed M Q) (a) : Q (tag a) (Space M a) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,s,f⟩ := g
  induction a with
  | point => exact h0
  | number => exact h1
  | truth => exact h2
  | family => exact h3 Nat
  | element => exact h4 ⟨Nat,0⟩
  | classOf => exact h5 Type
  | member => exact h6 ⟨Type,Nat⟩
  | series _ ih => exact s _ _ ih
  | arrow _ _ p q => exact f _ _ _ _ p q

theorem allowed {M v} : admissible M v ↔ ∃ x : Coord M, letter x = v := by
  constructor
  · obtain ⟨t,T,u⟩ := v
    intro h
    obtain ⟨a,e,g⟩ := h _ (exactTypes M)
    change tag a = t at e
    change Space M a = T at g
    subst t T
    exact ⟨⟨a,u⟩,rfl⟩
  rintro ⟨⟨a,v⟩,rfl⟩ Q g
  exact hasShape g a

theorem rows {M l} : good M l ↔ ∃ t : List (Coord M), line t = l := by
  constructor
  · intro b
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons x l ih =>
      obtain ⟨v,rfl⟩ := allowed.mp (b x (by simp))
      obtain ⟨t,rfl⟩ := ih (fun y w => b y (by simp [w]))
      exact ⟨v::t,rfl⟩
  rintro ⟨t,rfl⟩ v b
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
  exact allowed.mpr ⟨x,rfl⟩

end
end FlatTables
