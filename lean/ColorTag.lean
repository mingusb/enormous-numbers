import ColorLoom

/-! Stabilize the colour after the last block is introduced.
One word tree handles every assignment to the earlier positions. -/
namespace TreeColors
noncomputable section
namespace Dual
open Alphabet Ramsey

def tag (p : Partition) (a : Nat) := (List.range a).map p.name
def paint (C : Paint) (w u : Word) := C (u ++ w.map (fun i => u.getD i 0))

theorem tagEntry (p : Partition) {i a} (b : i < a) : (tag p a).getD i 0 = p.name i := by
  simp [List.getD_eq_getElem?_getD,tag,b]

theorem sameTag {p q : Partition} {k d} (cut : p.cut k = d) (e : p.pre k = q.pre k) :
    tag p (d+1) = tag q (d+1) := by
  apply List.map_congr_left
  intro i m
  have a := List.mem_range.mp m
  by_cases b : i = p.cut k
  · rw [b,p.hit,Partition.cutEq e,q.hit]
  exact Partition.agree e i (by omega)

theorem tagMenu {p : Partition} {k d} (cut : p.cut k = d) :
    tag p (d+1) ∈ menu (k+1) (d+1) := by
  apply has _ (by simp [tag])
  intro i m
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
  have a := List.mem_range.mp r
  have b : p.cut k < p.cut (k+1) := p.inc (Nat.lt_succ_self k)
  exact p.before _ _ (by omega)

theorem place {a w v} {C : Paint} (p : Partition) (t : Grove.Tree a w v) (f j) (u : ∀ i, i < j → f i < a) :
    paint C (Grove.level a w v f j) (tag p a) =
    C (tag p a ++ (Grove.level a w v f j).map p.name)
    := by
  unfold paint
  apply congrArg (fun z => C (tag p a ++ z))
  apply List.map_congr_left
  intro i m
  exact tagEntry p (Grove.sound t j u i m)

theorem interchangeable {a w v} (p : Partition) (f g : Rate)
    (e : ∀ i, p.name (f i) = p.name (g i)) (j) :
    (Grove.level a w v f j).map p.name = (Grove.level a w v g j).map p.name := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Grove.level,Grove.level,List.map_append,List.map_append,ih]
    apply congrArg (List.append _)
    unfold Grove.plug
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Stone.put]
    split
    · exact e _
    rfl

theorem trace {k d w v} {C : Paint} {p H : Partition}
    (t : Grove.Tree (d+1) w v)
    (m : ∀ j, H.pre (d+1+j) =
      List.range (d+1) ++ Grove.level (d+1) w v (fun i => d+1+i) j)
    (cut : p.cut k = d) :
    ∃ j f, (∀ i, i < j → f i < d+1) ∧
      C ((p.comp H).pre (k+1)) = paint C (Grove.level (d+1) w v f j) (tag p (d+1)) := by
  have b : p.cut k < p.cut (k+1) := p.inc (Nat.lt_succ_self k)
  let j := p.cut (k+1) - (d+1)
  let f := fun i => p.cut (p.name (d+1+i))
  have u (i) (h : i < j) : f i < d+1 := by
    have z := p.before (d+1+i) (k+1) (by unfold j at h; omega)
    exact Nat.lt_succ_of_le (Nat.le_trans (weak p.inc (Nat.le_of_lt_succ z)) (Nat.le_of_eq cut))
  have y : d+1+j = p.cut (k+1) := by unfold j;omega
  refine ⟨j,f,u,?_⟩
  have r : (p.comp H).pre (k+1) = (H.pre (p.cut (k+1))).map p.name := by
    unfold Partition.pre
    rw [mapChunk];rfl
  rw [r,← y,m,List.map_append,place p t f j u,
    interchangeable (a:=d+1) (w:=w) (v:=v) p (fun i => d+1+i) f (fun i => (p.hit _).symm) j]
  rfl

def Clear (C : Paint) (k d : Nat) (H : Partition) :=
  ∀ p q : Partition, p.cut k = d → p.pre k = q.pre k →
    C ((p.comp H).pre (k+1)) = C ((q.comp H).pre (k+1))

theorem smooth (k d n : Nat) (C : Paint) (b : ∀ w, C w < n) :
    ∃ H : Partition, H.Fixed (d+1) ∧ Clear C k d H := by
  let L := menu (k+1) (d+1)
  let D := fun w => L.map (paint C w)
  have col (w) : D w ∈ charts (List.range n) L :=
    chart _ _ (fun _ => List.mem_range.mpr (b _))
  obtain ⟨w,v,t,c,u⟩ := Grove.infinite (d+1) D _ col
  obtain ⟨H,r,m⟩ := weave t
  refine ⟨H,r,?_⟩
  intro p q e z
  have y := (Partition.cutEq z).symm.trans e
  obtain ⟨i,f,a,l⟩ := trace (C:=C) t m e
  obtain ⟨j,g,s,h⟩ := trace (C:=C) t m y
  rw [l,h,sameTag e z]
  exact List.map_inj_left.mp ((u i f a).trans (u j g s).symm) _ (tagMenu y)

end Dual

end
end TreeColors
