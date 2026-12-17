import ExchangeColours
import ExchangeCut

/-! Finitely many colours are possible. The union of all bounded
colour classes has a common bound, so the network optimum is attained. -/

namespace Exchanges
open Classical
noncomputable section

attribute [local irreducible] rounds lenses checks

theorem keepRead (l : List Test) (s : Office) : read l s ∈ sublists l := by
  induction l with
  | nil => simp [read,sublists]
  | cons a l ih =>
    rw [sublists,List.mem_append]
    by_cases e : a s
    · right;exact List.mem_map.mpr ⟨_,ih,by simp [read,e]⟩
    left
    simpa [read,e] using ih

def bounded (c : List Test) := ∃ m, ∀ j, hue rounds (start j) = c → j < m

theorem uniform (l : List (List Test)) :
    ∃ b, ∀ c ∈ l, bounded c → ∀ j, hue rounds (start j) = c → j < b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons c l ih =>
    obtain ⟨b,h⟩ := ih
    by_cases a : bounded c
    · obtain ⟨d,k⟩ := a
      refine ⟨b+d,?_⟩
      intro e u s j p
      rcases List.mem_cons.mp u with rfl|f
      · exact Nat.lt_of_lt_of_le (k j p) (Nat.le_add_left _ _)
      exact Nat.lt_of_lt_of_le (h e f s j p) (Nat.le_add_right _ _)
    refine ⟨b,?_⟩
    intro e u s
    rcases List.mem_cons.mp u with rfl|v
    · contradiction
    exact h e v s

theorem listAll : ∃ l : List Nat, l.Nodup ∧ ∀ i, i ∈ l ↔ eligible i := by
  obtain ⟨n,h⟩ := uniform (sublists (tests rounds))
  refine ⟨(List.range n).filter (fun i => decide (eligible i)),List.nodup_range.filter _,?_⟩
  intro i
  rw [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun a => ⟨h _ (keepRead _ _) a i rfl,a⟩⟩

theorem best : attainable eligible total ∧ ∀ t, attainable eligible t → t ≤ total := by
  obtain ⟨l,u,a⟩ := listAll
  rw [total,optimal u a]
  exact found u a

theorem certified {n : Nat} (a : ∀ i, i < n → eligible i) : quarter n ≤ total := by
  have k : ∀ i ∈ List.range n, eligible i := fun i c => a i (List.mem_range.mp c)
  obtain ⟨r,g,h⟩ := split (List.range n) List.nodup_range
  rw [List.length_range] at h
  exact best.2 _ ⟨_,_,List.nodup_range,k,g,h⟩

end
end Exchanges
