import FlatHard

namespace FlatTables
open Classical Census Harmonics
noncomputable section

abbrev Palette := Field → Prop

def initial : List Tag := [[0],[1],[2],[3],[4],[5],[6]]

def stages : Nat → List Tag
  | 0 => initial
  | n+1 =>
    let d := stages n
    d ++ d.map many ++ d.flatMap fun a => d.map (hom a)

theorem headTags : generators.map tag = initial := rfl

theorem allTags (k) : (axes k).map tag = stages k := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [stages,← h,axes,List.map_append,List.map_append,List.map_map,List.map_flatMap]
    congr 1
    · rw [List.map_map]
      rfl
    rw [List.flatMap_map]
    refine congrArg (fun f => (axes k).flatMap f) ?_
    funext x
    simp only [List.map_map]
    rfl

def through (s : Palette) (q : Column) := ∃ p, s p ∧ pull p = q

def typing (l : List Tag) (p : Field) := ∃ t, t ∈ l ∧ p = hasTag t

theorem typed {l : List Axis} {q} :
    through (typing (l.map tag)) q ↔ ∃ a ∈ l, q = valid a := by
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,rfl⟩
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp h
    exact ⟨a,b,readTag a⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨_,⟨_,List.mem_map_of_mem b,rfl⟩,readTag a⟩

def beginWith (p : Field) := p ∈ basic ∨ typing initial p

theorem started : through beginWith =
    (fun q => q ∈ atoms ∨ ∃ a ∈ generators, q = valid a) := by
  funext q
  apply propext
  rw [← readAll,← typed]
  change (∃ p, (p ∈ basic ∨ typing initial p) ∧ pull p = q) ↔ _
  simp only [List.mem_map,headTags,through,or_and_right,exists_or]

def coarse (s : Palette) (p : Field) :=
  ∀ M z l N w t, good M l → good N t →
    (∀ r, s r → (r M z l ↔ r N w t)) → (p M z l ↔ p N w t)

theorem coarseRead (s p) : coarse s p ↔ span (through s) (pull p) := by
  constructor
  · intro g M z l N w t h
    exact g _ _ _ _ _ _ (rows.mpr ⟨l,rfl⟩) (rows.mpr ⟨t,rfl⟩)
      (fun r e => h (pull r) ⟨r,e,rfl⟩)
  intro h M z l N w t g f u
  obtain ⟨l,rfl⟩ := rows.mp g
  obtain ⟨t,rfl⟩ := rows.mp f
  apply h M z l N w t
  rintro _ ⟨r,v,rfl⟩
  exact u _ v

theorem throughCoarse (s) : through (coarse s) = span (through s) := by
  funext q
  apply propext
  constructor
  · rintro ⟨r,p,rfl⟩
    exact (coarseRead _ _).mp p
  intro h
  exact ⟨restore q,(coarseRead _ _).mpr (by rwa [restores]),restores q⟩

end
end FlatTables
