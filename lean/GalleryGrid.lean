import GalleryRanks

namespace Galleries
open Classical
noncomputable section

def before (a b : Cell) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def strip (t i : Nat) : List Cell := (List.range t).map (fun j => (i,j))
def grid (t : Nat) := (List.range t).flatMap (strip t)

theorem inStrip {t i : Nat} {c : Cell} : c ∈ strip t i ↔ c.1 = i ∧ c.2 < t := by
  rcases c with ⟨a,b⟩
  simp [strip,eq_comm,and_comm]
  grind

theorem inGrid {t : Nat} {c : Cell} : c ∈ grid t ↔ c.1 < t ∧ c.2 < t := by
  simp [grid,inStrip]
  grind

theorem gridArea (t) : (grid t).length = t*t := by
  have size (l : List Nat) : (l.flatMap (strip t)).length = l.length*t := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [strip]
  rw [grid,size,List.length_range]

theorem ordered (t : Nat) : (grid t).Pairwise before := by
  have seq (l : List Nat) (p : l.Pairwise (fun x y => x < y)) :
      (l.flatMap (strip t)).Pairwise before := by
    induction l with
    | nil => exact .nil
    | cons i l ih =>
      rw [List.flatMap_cons,List.pairwise_append]
      obtain ⟨a,b⟩ := List.pairwise_cons.mp p
      refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => Or.inr ⟨rfl,h⟩)),ih b,?_⟩
      intro x u y v
      obtain ⟨k,h,w⟩ := List.mem_flatMap.mp v
      left
      rw [(inStrip.mp u).1,(inStrip.mp w).1]
      exact a _ h
  exact seq _ List.pairwise_lt_range

theorem noCopies {l : List Cell} (a : l.Pairwise before) : l.Nodup := by
  apply a.imp
  rintro x y b rfl
  unfold before at b
  omega

def layout (B : Board) (t : Nat) := (grid t).filter (fun c => decide (B c))

theorem seated {B : Board} {t} (h : ∀ c, B c → c.1 < t ∧ c.2 < t) : lists B (layout B t) := by
  refine ⟨(noCopies (ordered t)).filter _,?_⟩
  intro c
  rw [layout,List.mem_filter,inGrid,decide_eq_true_eq]
  exact ⟨And.right,fun a => ⟨h c a,a⟩⟩

end
end Galleries
