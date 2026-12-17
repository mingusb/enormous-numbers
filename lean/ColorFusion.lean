import ColorTag

/-! Fuse the successive refinements. Stage d stabilizes every cut at
or below d. The final partition is determined by its finite prefixes. -/
namespace TreeColors
open Classical
noncomputable section
namespace Dual
open Alphabet Ramsey Partition

theorem chunkSplit (f : Rate) (i j) (h : i < j) :
    ∃ u, chunk j f = chunk i f ++ f i :: u := by
  induction i generalizing f j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact ⟨_,rfl⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨u,e⟩ := ih (fun t => f (t+1)) j (by omega)
      exact ⟨u,by rw [chunk,chunk,e];rfl⟩

theorem threads (p : Partition) : Threads p.pre := by
  refine ⟨p.colors,?_⟩
  intro i
  obtain ⟨u,e⟩ := chunkSplit p.name (p.cut i) (p.cut (i+1)) (p.inc (Nat.lt_succ_self i))
  rw [p.hit] at e
  exact ⟨u,e⟩

def Stable (C : Paint) (k d : Nat) (p : Partition) :=
  ∀ i, i < d → Clear C k i p

theorem advance {C k d n} (b : ∀ w, C w < n)
    {P} (h : Stable C k d P) :
    ∃ T, Stable C k (d+1) T ∧ ∀ i, i ≤ d → T.pre i = P.pre i := by
  obtain ⟨H,m,s⟩ := smooth k d n (C ∘ P.expand) (fun _ => b _)
  refine ⟨H.comp P,?_,?_⟩
  · intro i l p q a e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|r
    · have g := s p q a e
      simp only [Function.comp_apply,merge] at g
      exact g
    have j := (cutEq e).symm.trans a
    exact h _ r (p.comp H) (q.comp H) (by
      rw [← len,keep m (show p.cut k < d+1 by omega),len,a])
      (by rw [keep m (show p.cut k < d+1 by omega),keep m (show q.cut k < d+1 by omega),e])
  intro i a
  rw [← merge,show H.pre i = List.range i from ?_]
  · rw [expand,List.length_range]
    exact List.map_congr_left (f:=fun j => (List.range i).getD j 0) (g:=id)
      (l:=P.pre i) (by
        intro j t
        have u := P.colors i j t
        simp [List.getD_eq_getElem?_getD,u]) |>.trans (List.map_id _)
  unfold pre
  rw [m i (by omega)]
  apply List.ext_getElem (by simp [lengthChunk])
  intro j x y
  have u := List.length_range (n:=i)
  have w : j < i := by omega
  have r := KeySet.atIndex H.name w
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem x,fixedName m j (by omega)] at r
  exact r.trans (List.getElem_range y).symm

theorem fuse {n} (k : Nat) (C : Paint) (b : ∀ w, C w < n) :
    ∃ p : Partition, ∀ i, Clear C k i p := by
  let Stage := fun d => Subtype (Stable C k d)
  let step := fun d (s : Stage d) => advance b s.property
  let state : (d : Nat) → Stage d := Nat.rec
    (motive:=Stage) ⟨Partition.trivial,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    (fun d s => ⟨choose (step d s),(choose_spec (step d s)).1⟩)
  let p := fun d => (state d).val
  have next (d i) (a : i ≤ d) : (p (d+1)).pre i = (p d).pre i :=
    (choose_spec (step d (state d))).2 i a
  have late (i d) (a : i ≤ d) : (p d).pre i = (p i).pre i := by
    induction a with
    | refl => rfl
    | step _ ih => exact (next _ _ (by omega)).trans ih
  have t : Threads (fun i => (p i).pre i) := by
    refine ⟨fun i => (p i).colors i,?_⟩
    intro i
    obtain ⟨u,r⟩ := (threads (p (i+1))).2 i
    exact ⟨u,r.trans (by rw [next i i (Nat.le_refl _)])⟩
  obtain ⟨P,e⟩ := realize t
  have link (q : Partition) (d) (h : q.cut (k+1) ≤ d) :
      (q.comp P).pre (k+1) = (q.comp (p d)).pre (k+1) := by
    rw [← merge,← merge,expand,expand,len,e,late _ _ h]
  refine ⟨P,?_⟩
  intro i q r a g
  let d := q.cut (k+1)+r.cut (k+1)+i+1
  rw [link q d (by unfold d;omega),link r d (by unfold d;omega)]
  exact (state d).property i (by unfold d;omega) q r a g

def Mono (C : Paint) (k : Nat) (p : Partition) (c : Nat) :=
  ∀ q : Partition, C ((q.comp p).pre k) = c

theorem infinite (k : Nat) {n} (C : Paint) (b : ∀ w, C w < n) :
    ∃ p c, Mono C k p c := by
  induction k generalizing C with
  | zero =>
    refine ⟨Partition.trivial,C [],?_⟩
    intro q
    rw [pre,first,chunk]
  | succ k ih =>
    obtain ⟨P,t⟩ := fuse k C b
    let rep := fun w : Word => if h : ∃ q : Partition, q.pre k = w then choose h else Partition.trivial
    let D := fun w => C (((rep w).comp P).pre (k+1))
    obtain ⟨Q,c,u⟩ := ih D (fun _ => b _)
    refine ⟨Q.comp P,c,?_⟩
    intro q
    let w := (q.comp Q).pre k
    have z : ∃ r : Partition, r.pre k = w := ⟨q.comp Q,rfl⟩
    have y : (rep w).pre k = w := by
      unfold rep
      rw [dite_eq_left z]
      exact choose_spec z
    exact (t _ (q.comp Q) (rep w) rfl y.symm).trans (u q)

end Dual

end
end TreeColors
