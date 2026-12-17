import CensusPanel
import CensusFinite

/-! Enumerate covers symbolically by selecting sublists twice, first to
encode one cell and then to choose any collection of cells. -/
namespace Census
open Classical
noncomputable section
universe u

def picks {α : Type u} : List α → List (List α)
  | [] => [[]]
  | x :: l => picks l ++ (picks l).map (x :: ·)

theorem selected {α : Type u} (p : α → Bool) (l : List α) : l.filter p ∈ picks l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons x l ih =>
    rw [List.filter_cons,picks]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    exact List.mem_append_left _ ih

def finiteColumns (S : Column → Prop) := ∃ l : List Column, ∀ p, S p → p ∈ l

def cell (l : List Column) (M z t) := l.filter fun p => decide (p M z t)
def observe (l : List Column) (u : List (List Column)) : Column :=
  fun M z t => cell l M z t ∈ u

theorem insideCell {p l M z t} (e : p ∈ l) : p ∈ cell l M z t ↔ p M z t := by
  simp only [cell,List.mem_filter,e,true_and,decide_eq_true_eq]

theorem spanFinite {S} (s : finiteColumns S) : finiteColumns (span S) := by
  obtain ⟨l,m⟩ := s
  refine ⟨(picks (picks l)).map (observe l),?_⟩
  intro q h
  let ok (x : List Column) := decide (∃ M z t, cell l M z t = x ∧ q M z t)
  refine List.mem_map.mpr ⟨_,selected ok (picks l),?_⟩
  funext M z t
  apply propext
  rw [observe,List.mem_filter]
  constructor
  · rintro ⟨_,a⟩
    obtain ⟨N,w,b,r,k⟩ := of_decide_eq_true a
    apply (h _ _ _ _ _ _ ?_).mp k
    intro p y
    rw [← insideCell (M:=N) (z:=w) (t:=b) (m p y),r]
    exact insideCell (m p y)
  intro a
  exact ⟨selected _ _,decide_eq_true ⟨M,z,t,rfl,a⟩⟩

theorem finiteEvery (d : Nat) : finiteColumns (algebra d) := by
  induction d with
  | zero =>
    apply spanFinite
    refine ⟨atoms ++ generators.map valid,?_⟩
    rintro p (h | ⟨a,u,rfl⟩)
    · exact List.mem_append_left _ h
    exact List.mem_append_right _ (List.mem_map_of_mem u)
  | succ k ih =>
    obtain ⟨l,c⟩ := ih
    apply spanFinite
    refine ⟨((axes (k+1)).map valid ++ l) ++ operations.flatMap l.map,?_⟩
    rintro p (⟨a,u,rfl⟩ | h | ⟨f,t,q,b,rfl⟩)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem u))
    · exact List.mem_append_left _ (List.mem_append_right _ (c p h))
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,t,List.mem_map_of_mem (c q b)⟩)

theorem finitePanel : covered panel := by
  obtain ⟨l,c⟩ := finiteEvery rounds
  refine ⟨l.map (fun q z => ∃ M, q M z []),?_⟩
  rintro p ⟨q,u,rfl⟩
  exact List.mem_map_of_mem (c q u)

end
end Census
