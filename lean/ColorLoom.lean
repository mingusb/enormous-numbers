import ColorRigid

namespace TreeColors
noncomputable section
namespace Dual
open Alphabet Ramsey

def Threads (w : Nat → Word) :=
  (∀ j, Good j (w j)) ∧ ∀ j, ∃ u, w (j+1) = w j ++ j :: u

theorem realize {w} (t : Threads w) : ∃ p : Partition, ∀ j, p.pre j = w j := by
  let r := fun j => (w j).length
  have inc : Increases r := by
    apply increasesOfStep
    intro j
    obtain ⟨u,e⟩ := t.2 j
    simp [r,e]
  have keep (i j k) (m : i < r j) (b : j ≤ k) :
      (w k).getD i 0 = (w j).getD i 0 := by
    induction b with
    | refl => rfl
    | @step l h ih =>
      obtain ⟨u,e⟩ := t.2 l
      have q : i < (w l).length := Nat.lt_of_lt_of_le m (weak inc h)
      rw [e,List.getD_eq_getElem?_getD,List.getElem?_append_left q,
        ← List.getD_eq_getElem?_getD,ih]
  let f := fun i => (w (i+1)).getD i 0
  have law (j i) (b : i < r j) : f i = (w j).getD i 0 := by
    have a := Front.order inc (i+1)
    have y : i < r (i+1) := by omega
    exact (keep i (i+1) (j+i+1) y (by omega)).symm.trans (keep i j _ b (by omega))
  have hit (j) : f (r j) = j := by
    obtain ⟨u,e⟩ := t.2 j
    rw [law (j+1) _ (inc (Nat.lt_succ_self _)),e,List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have before (i j) (b : i < r j) : f i < j := by
    have l : i < (w j).length := b
    rw [law _ _ b,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem l]
    exact t.1 _ _ (List.getElem_mem ..)
  refine ⟨⟨f,r,hit,before⟩,?_⟩
  intro j
  change chunk (r j) f = w j
  apply List.ext_getElem (lengthChunk _ _)
  intro i a b
  have z := (KeySet.atIndex f (show i < r j from b)).trans (law _ _ b)
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at z
  exact z

def loom (a : Nat) (w : Word) (v : Nat → Word) (j : Nat) :=
  if j < a then List.range j else
  List.range a ++ Grove.level a w v (fun i => a+i) (j-a)

theorem ordered {a w v} (t : Grove.Tree a w v) : Threads (loom a w v) := by
  have ok (j) : Good (a+j) (Grove.level a w v (fun i => a+i) j) := by
    induction j with
    | zero => exact t.1
    | succ j ih =>
      rw [Grove.level]
      apply join (fun _ e => Nat.lt_succ_of_lt (ih _ e))
      intro x e
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp e
      have b := (t.2 j).1 i m
      unfold Stone.put
      split <;> omega
  have line (i) : Good i (List.range i) := fun _ m => List.mem_range.mp m
  constructor
  · intro j
    unfold loom
    split
    · exact line _
    have e := ok (j-a)
    rw [show a+(j-a)=j by omega] at e
    exact join (fun x m => Nat.lt_of_lt_of_le (line a x m) (by omega)) e
  intro j
  by_cases q : j+1 < a
  · exact ⟨[],by rw [loom,ite_eq_left q,loom,ite_eq_left (by omega),List.range_succ]⟩
  by_cases l : j < a
  · obtain rfl : a = j+1 := by omega
    exact ⟨w,by simp [loom, List.range_succ,Grove.level]⟩
  obtain ⟨u,m⟩ := (t.2 (j-a)).2
  refine ⟨u.map (Stone.put a j),?_⟩
  rw [loom,ite_eq_right q,loom,ite_eq_right l,show j+1-a=j-a+1 by omega,
    Grove.level,Grove.plug,m,List.map_cons,show a+(j-a)=j by omega,List.append_assoc]
  simp [Stone.put]

theorem weave {a w v} (t : Grove.Tree a w v) :
    ∃ p : Partition, p.Fixed a ∧ ∀ j, p.pre (a+j) =
      List.range a ++ Grove.level a w v (fun i => a+i) j := by
  obtain ⟨p,h⟩ := realize (ordered t)
  refine ⟨p,fun i b => ?_,fun j => ?_⟩
  · rw [← p.len,h,loom,ite_eq_left b,List.length_range]
  rw [h,loom,ite_eq_right (by omega),Nat.add_sub_cancel_left]

end Dual

end
end TreeColors
