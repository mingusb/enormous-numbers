import ColorHarmonics
import HarmonicsJoint

namespace Harmonics
open Classical Jack
noncomputable section

def reading : Box → Stream
  | ⟨.time,.flag,f⟩ => output f
  | _ => fun _ => false

theorem finiteBank : small bank := by
  refine ⟨(rack limit).map reading,?_⟩
  rintro p ⟨f,e,rfl⟩
  exact List.mem_map.mpr ⟨⟨time,flag,f⟩,e,rfl⟩

theorem minimum : score bank demand ∧ ∀ j, score bank j → demand ≤ j :=
  optimal finiteBank

def stocked (b : Box) (n : Nat) := b ∈ rack n
def available (j : Jack) (n : Nat) := j ∈ ports (rack n)

variable {a b : Box} {k n m : Nat} {i j t : Jack}

theorem stocked.more (h : stocked b n) : stocked b (n+1) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem stocked.grow (h : stocked b n) (v : n ≤ m) : stocked b m := by
  induction v with
  | refl => exact h
  | step _ ih => exact ih.more

theorem stocked.left (h : stocked b n) : available b.src n :=
  List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem stocked.right (h : stocked b n) : available b.dst n :=
  List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem available.grow (h : available j n) (v : n ≤ m) : available j m := by
  obtain ⟨b,e,q⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨b,stocked.grow e v,q⟩

theorem primitive (e : b ∈ fixed) : stocked b 0 := List.mem_append_left _ e

theorem ready (s : j ∈ bases) : available j 0 := by
  have h : stocked (direct j) 0 :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,s,List.mem_append_left _ (by simp)⟩)
  exact h.left

theorem available.equip (u : available j n)
    (s : b ∈ [direct j,erase j,equal j,clear j,lead j]) : stocked b (n+1) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j,u,List.mem_append_left _ s⟩)))

theorem available.both (u : available i n) (v : available j m)
    (s : b ∈ [first i j,second i j,plug i j,direct (.map i j)]) :
    stocked b (max n m+1) := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,u.grow (Nat.le_max_left _ _),List.mem_append_right _ (List.mem_append_right _ ?_)⟩)))
  exact List.mem_flatMap.mpr ⟨j,v.grow (Nat.le_max_right _ _),s⟩

theorem available.fit (u : available j n) (s : b ∈ fitting j) : stocked b (n+1) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j,u,List.mem_append_right _ (List.mem_append_left _ s)⟩)))

theorem available.product (u : available i n) (v : available j m) :
    available (tensor i j) (max n m+1) :=
  (u.both v (b:=first i j) (by simp)).left

theorem available.arrow (u : available i n) (v : available j m) :
    available (.map i j) (max n m+1) :=
  (u.both v (b:=direct (.map i j)) (by simp)).left

theorem available.list (u : available i n) : available (bus i) (n+1) :=
  (u.equip (b:=clear i) (by simp)).right

theorem stocked.splice {c} (u : stocked a n) (v : stocked b m)
    (s : c ∈ serial a b ++ fork a b) : stocked c (max n m + 1) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,u.grow (Nat.le_max_left _ _),
    List.mem_flatMap.mpr ⟨_,v.grow (Nat.le_max_right _ _),s⟩⟩)

theorem stockSeq {p : Link i j} {q : Link j t}
    (u : stocked ⟨i,j,p⟩ n) (v : stocked ⟨j,t,q⟩ m) :
    stocked ⟨i,t,fun Y x => q Y (p Y x)⟩ (max n m + 1) :=
  u.splice v (List.mem_append_left _ (by simp [serial]))

theorem stockPair {p : Link i j} {q : Link i t}
    (u : stocked ⟨i,j,p⟩ n) (v : stocked ⟨i,t,q⟩ m) :
    stocked ⟨i,tensor j t,fun Y x => (p Y x,q Y x)⟩ (max n m + 1) :=
  u.splice v (List.mem_append_right _ (by simp [fork]))

theorem stockCurry {p : Link (tensor i j) t} (u : stocked ⟨tensor i j,t,p⟩ n) :
    stocked ⟨i,.map j t,fun Y x y => p Y (x,y)⟩ (n+1) :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_,u,List.mem_cons_self⟩)))

end
end Harmonics
