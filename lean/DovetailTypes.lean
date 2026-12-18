import ColorDovetail

namespace Dovetail.Code
open Classical
noncomputable section
universe u v w z

/-! Type formation bounds for the finite instruction dictionary. -/
def inside (A : Type u) [Track.{u}] (p : Pool) := A ∈ Track.types.{u} p

class Layer.{i} [Track.{i}] : Prop where
  keep : ∀ {p} {A : Type i}, inside A p → inside A (enrich p)
  list : ∀ {p} {A : Type i}, inside A p → inside (List A) (enrich p)
  one : ∀ {p} {A : Type i} {o}, inside A p → o ∈ oneSort A → o ∈ dictionary p

class Edge.{i,j} [Track.{i}] [Track.{j}] [Track.{max i j}] : Prop where
  arr : ∀ {p} {A : Type i} {B : Type j},
    inside.{i} A p → inside.{j} B p → inside.{max i j} (A → B) (enrich p)
  two : ∀ {p} {A : Type i} {B : Type j} {o},
    inside.{i} A p → inside.{j} B p → o ∈ twoSorts.{i,j} A B → o ∈ dictionary p

theorem arrIn {l : List (Type u)} {r : List (Type v)} {A B} (a : A ∈ l) (b : B ∈ r) :
    (A → B) ∈ arrowsAt l r :=
  List.mem_flatMap.mpr ⟨_,a,List.mem_map_of_mem b⟩

theorem pairIn [Track.{u}] [Track.{v}] [Track.{max u v}]
    {l : List (Type u)} {r : List (Type v)} {A B} {o}
    (a : A ∈ l) (b : B ∈ r) (w : o ∈ twoSorts.{u,v} A B) :
    o ∈ twoBanks.{u,v} l r :=
  List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr ⟨_,b,w⟩⟩

instance : Layer.{0} where
  keep {p A} h := by
    show A ∈ (enrich p).low
    simp only [enrich,List.mem_append]
    exact .inl (.inl h)
  list {p A} h := by
    show List A ∈ (enrich p).low
    simp only [enrich,List.mem_append]
    exact .inl (.inr (List.mem_map_of_mem h))
  one {p A o} h w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨_,h,w⟩))))))

instance : Layer.{9} where
  keep {p A} h := by
    show A ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inl (.inl (.inl h)))
  list {p A} h := by
    show List A ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map_of_mem h))))
  one {p A o} h w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨_,h,w⟩)))))

instance : Edge.{0,0} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).low
    simp only [enrich,List.mem_append]
    exact .inr (arrIn a b)
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inl (.inr (pairIn.{0,0} a b w))))

instance : Edge.{0,9} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inl (.inr (arrIn a b)))
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inl (.inr (pairIn.{0,9} a b w)))

instance : Edge.{9,0} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inl (.inr (arrIn a b))
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inl (.inr (pairIn.{9,0} a b w))

instance : Edge.{9,9} where
  arr {p A B} a b := by
    show (A → B) ∈ (enrich p).high
    simp only [enrich,List.mem_append]
    exact .inr (arrIn a b)
  two {p A B o} a b w := by
    simp only [dictionary,List.mem_append]
    exact .inr (pairIn.{9,9} a b w)

end
end Dovetail.Code
