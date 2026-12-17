import GalleryRuns

/-! The two maximal lengths at an endpoint give its coordinates.
No two endpoints can occupy the same cell. -/

namespace Galleries
open Classical
noncomputable section

variable {f : Score} {r : Nat → Nat → Prop} {i j k n : Nat} {B : Board}

theorem path.bound (h : path f r i k) : k ≤ i := by
  induction h with
  | start _ => exact Nat.zero_le _
  | step _ e _ u => exact Nat.lt_of_le_of_lt u e

theorem peak {P : Nat → Prop} (a : P 0) (b : ∀ k, P k → k ≤ n) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  induction n with
  | zero => exact ⟨_,a,b⟩
  | succ n ih =>
    by_cases e : P (n+1)
    · exact ⟨_,e,b⟩
    exact ih fun k p => Nat.le_of_lt_succ <| Nat.lt_of_le_of_ne (b k p) (fun v => e (Eq.mp (congrArg P v) p))

theorem longest (f : Score) (r : Nat → Nat → Prop) (i : Nat) :
    ∃ k, path f r i k ∧ ∀ m, path f r i m → m ≤ k :=
  peak (.start i) (n:=i) fun _ h => h.bound

def height (f : Score) (r : Nat → Nat → Prop) (i : Nat) :=
  choose (longest f r i)

def place (f : Score) (i : Nat) : Cell :=
  (height f (fun x y => x < y) i, height f (fun x y => y < x) i)

theorem higher (b : i < j) (a : r (f i) (f j)) : height f r i < height f r j :=
  (choose_spec (longest f r j)).2 _ (.step (choose_spec (longest f r i)).1 b a)

theorem different (b : i < j) (a : f i ≠ f j) : place f i ≠ place f j := by
  intro e
  rcases Nat.lt_or_gt_of_ne a with u|v
  · exact Nat.ne_of_lt (higher (r:=fun x y => x < y) b u) (congrArg Prod.fst e)
  exact Nat.ne_of_lt (higher (r:=fun x y => y < x) b v) (congrArg Prod.snd e)

theorem seats (p : play B f n) : ∃ l : List Cell, l.Nodup ∧ (∀ c ∈ l, B c) ∧ l.length = n := by
  refine ⟨(List.range n).map (place f),?_,?_,by simp⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j u v h
    have w : j < n := by simpa using v
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
    exact different h (p.1 _ _ h w)
  intro c e
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp e
  exact p.2 i (List.mem_range.mp a) _ _ (choose_spec (longest _ _ _)).1 (choose_spec (longest _ _ _)).1

theorem upper {l} (s : lists B l) (p : play B f n) : n ≤ l.length := by
  obtain ⟨a,u,b,e⟩ := seats p
  exact e ▸ u.length_le_of_subset fun {c} h => (s.2 c).mpr (b c h)

end
end Galleries
