import DistancesPattern

/-! Any finite number of layers yields only finitely many possible
observations. This does not assume finitely many choices of a row. -/
namespace Distances
open Classical
noncomputable section

universe u

def parts {α : Type u} : List α → List (List α)
  | [] => [[]]
  | x::l => parts l ++ (parts l).map (x::·)

def masks {α : Type u} (s : List α) : List (α → Prop) :=
  (parts s).map fun u x => x ∈ u

theorem keep {α : Type u} (p : α → Prop) (l : List α) :
    l.filter (fun x => decide (p x)) ∈ parts l := by
  induction l with
  | nil => simp [parts]
  | cons h t ih =>
    rw [parts,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact List.mem_append_left _ ih

theorem masked {α : Type u} (p : α → Prop) (s : List α)
    (a : ∀ x, p x → x ∈ s) : p ∈ masks s := by
  refine List.mem_map.mpr ⟨_,keep p s,?_⟩
  funext x
  apply propext
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨a x h,h⟩⟩

theorem many (m h) :
    ∃ l : List (Print h), ∀ a, impression m a h ∈ l := by
  induction h generalizing m with
  | zero =>
    let cells := (List.range m).flatMap fun i => columns.map fun c => (i,c)
    have avail (p) (u : legal m p) : p ∈ cells :=
      List.mem_flatMap.mpr ⟨_,List.mem_range.mpr u.1,List.mem_map.mpr ⟨_,u.2,rfl⟩⟩
    let pairs := cells.flatMap fun p => cells.map fun q => (p,q)
    refine ⟨masks pairs,fun a => masked (matrix m a) pairs ?_⟩
    exact fun p u => List.mem_flatMap.mpr
      ⟨_,avail _ u.1,List.mem_map.mpr ⟨_,avail _ u.2.1,rfl⟩⟩
  | succ h ih =>
    obtain ⟨l,b⟩ := ih (m+1)
    refine ⟨masks l,fun a => masked (fun t => ∃ r, impression (m+1) (extend a r) h = t) l ?_⟩
    rintro _ ⟨_,rfl⟩
    exact b _

theorem uniform {α : Type u} (f : Nat → α) (l : List α) :
    ∃ k, ∀ i, f i ∈ l → (∃ b, ∀ j, f j = f i → j < b) → i < k := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨k,u⟩ := ih
    by_cases h : ∃ b, ∀ j, f j = a → j < b
    · obtain ⟨b,d⟩ := h
      refine ⟨max k b,fun i w r => ?_⟩
      rcases List.mem_cons.mp w with t|t
      · have := d i t
        omega
      have := u i t r
      omega
    refine ⟨k,fun i w r => ?_⟩
    rcases List.mem_cons.mp w with t|t
    · rw [t] at r
      exact absurd r h
    exact u i t r

theorem cut : ∃ k, ∀ i, rare pattern i → i < k := by
  obtain ⟨l,s⟩ := many 1 layers
  obtain ⟨k,t⟩ := uniform (fun i => impression 1 (fun _ => origin i) layers) l
  exact ⟨k,fun i h => t i (s _) (by
    obtain ⟨b,v⟩ := h
    exact ⟨b,fun j r => v j r.symm⟩)⟩

end
end Distances
