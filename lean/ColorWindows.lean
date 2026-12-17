import ColorErdos

namespace TreeColors
open Classical
noncomputable section
namespace Positions

def window (w : Word) (k i : Nat) := ((w.drop i).take k).reverse

variable {w : Word} {n k i j : Nat}

theorem len (h : i+k ≤ w.length) : ((w.drop i).take k).length = k := by
  simp only [List.length_take,List.length_drop]
  exact Nat.min_eq_left (by omega)

theorem selected (h : i+k ≤ w.length) : part k w.reverse (window w k i) :=
  ⟨((List.take_sublist _ _).trans (List.drop_sublist _ _)).reverse,
    List.length_reverse.trans (len h)⟩

theorem atPos (h : i+k ≤ w.length) (g : j < k) :
    (window w k i)[j]? = some (w[i+(k-1-j)]' (by omega)) := by
  have p : j < (window w k i).length := by rw [(selected h).2]; exact g
  unfold window at p ⊢
  rw [List.getElem?_eq_getElem p,List.getElem_reverse,List.getElem_take,List.getElem_drop]
  congr 2
  rw [len h]

theorem asc (p : w.Pairwise (· < ·)) {a b : Nat} (h : a < b) (t : b < w.length) :
    w[a] < w[b] := List.pairwise_iff_getElem.mp p _ _ (by omega) t h

theorem plain {C : Ramsey.Paint} {I}
    (p : w.Pairwise (· < ·)) (b : ∀ v, C v < n) (l : n+k ≤ w.length)
    (r : canonical k I C w.reverse) :
    ∀ j, j < k → ¬ I j := by
  intro t g h
  let f i := C (window w k i)
  have d : ((List.range (n+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j a e v
    have m := List.mem_range.mp e
    have x : i+k ≤ w.length := by omega
    have y : j+k ≤ w.length := by omega
    intro eq
    have u := (r _ _ (selected x) (selected y)).mp eq t g h
    rw [atPos x g,atPos y g] at u
    exact Nat.ne_of_lt (asc p (Nat.add_lt_add_right v (k-1-t)) (by omega)) (Option.some.inj u)
  have a : (List.range (n+1)).map f ⊆ List.range n := by
    intro x u
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    exact List.mem_range.mpr (b _)
  have z := d.length_le_of_subset a
  simp at z
  omega

def read (w : Word) : Rate := fun j => w.getD j 0
theorem gets (e : i < w.length) : read w i = w[i] := by
  rw [read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];rfl

theorem views (h : i+k ≤ w.length) (p : 2 ≤ k) :
    read (window w k i) (k-1) = read w i ∧
    read (window w k i) (k-2) = read w (i+1) := by
  have a := atPos h (show k-1 < k by omega)
  have b := atPos h (show k-2 < k by omega)
  simp only [read,List.getD_eq_getElem?_getD,a,b,Nat.sub_self,Nat.add_zero,
    show k-1-(k-2) = 1 by omega,
    List.getElem?_eq_getElem (show i < w.length by omega),
    List.getElem?_eq_getElem (show i+1 < w.length by omega),Option.getD_some,true_and]

theorem hard {n k} (h : 4 ≤ n) (p : 2 ≤ k) : Vectors.run n n ≤ endPoint n k := by
  obtain ⟨x,b,q⟩ := (Vectors.exactRun n n).1
  let N := Vectors.run n n
  have mark (i j : Nat) : ∃ a : Fin n, i < j → j < N → x j a < x i a := by
    by_cases v : i < j ∧ j < N
    · obtain ⟨a,e⟩ := Classical.not_forall.mp (q _ _ v.1 v.2)
      exact ⟨a,fun _ _ => Nat.lt_of_not_ge e⟩
    exact ⟨⟨0,by omega⟩,fun r s => False.elim (v ⟨r,s⟩)⟩
  let m := fun i j => choose (mark i j)
  let C : Ramsey.Paint := fun w => (m (read w (k-1)) (read w (k-2))).val
  apply (exactRun n k).2
  refine ⟨C,?_⟩
  rintro ⟨l,r,u,⟨a,e,t⟩,I,g⟩
  let v := l.reverse
  have z : v.reverse = l := List.reverse_reverse _
  have y : v.Pairwise (· < ·) := List.pairwise_reverse.mpr r
  rw [← z,List.length_reverse] at t
  rw [← z] at g
  have free := plain y (C:=C) (n:=n) (fun _ => Fin.isLt _) (by omega) g
  have small (i) (s : i < v.length) : read v i < N := by
    rw [gets s]
    exact u _ (List.mem_reverse.mp (List.getElem_mem s))
  have d (i j) (g : i < j) (r : j < v.length) : read v i < read v j := by
    rw [gets (by omega : i < v.length),gets r]
    exact asc y g r
  have low : read v 0 ≤ a := by
    have ev : a ∈ v := List.mem_reverse.mpr e
    obtain ⟨i,l,w⟩ := List.mem_iff_getElem.mp ev
    rw [← w,← gets l]
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (d _ _ (by omega) l)
  have view (i) (e : i+k ≤ v.length) :
      C (window v k i) = (m (read v i) (read v (i+1))).val := by
    unfold C
    rw [(views e p).1,(views e p).2]
  let c := m (read v 0) (read v 1)
  have falls (i) (s : i < n+a+1) : x (read v (i+1)) c < x (read v i) c := by
    have s0 : 0+k ≤ v.length := by omega
    have si : i+k ≤ v.length := by omega
    have eq := (g _ _ (selected s0) (selected si)).mpr (fun j f t => False.elim (free j f t))
    rw [view _ s0,view _ si] at eq
    have r : c = m (read v i) (read v (i+1)) := Fin.ext eq
    rw [r]
    exact choose_spec (mark _ _) (d _ _ (by omega) (by omega)) (small _ (by omega))
  have bound := b _ (small 0 (by omega)) c
  have no := Ramsey.strictlyDown (x:=fun i => x (read v i) c) falls
  omega

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < endPoint n n :=
  Nat.lt_of_lt_of_le (Vectors.above _ h) (hard h (by omega))
end Positions

theorem sixtySixthLarge : 256 ≤ sixtySixthEntry :=
  Nat.le_trans sixtyFifthLarge (Nat.le_of_lt sixtySixthWins)

namespace PlotScale
theorem sixtySeventhJump : unit sixtySixthEntry < sixtySeventhEntry :=
  Positions.lower (Nat.le_trans (by decide) sixtySixthLarge)
end PlotScale

theorem sixtySeventhWins : sixtySixthEntry < sixtySeventhEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) sixtySixthLarge)) PlotScale.sixtySeventhJump

end
end TreeColors
