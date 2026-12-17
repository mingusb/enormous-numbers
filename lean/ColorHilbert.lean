import ColorIdeals

/-! A least possible leading exponent at each strict extension
cannot be divisible by an earlier leading exponent. -/
namespace TreeColors
open Classical
noncomputable section
namespace Ideals
open Vectors

variable {d : Nat} {f : Nat → Poly d} {i j : Nat}

def Added (f : Nat → Poly d) (i : Nat) (x : Vec d) :=
  ∃ p, Span (Past f (i+1)) p ∧ ¬Span (Past f i) p ∧ Lead p x

theorem least (P : Vec d → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, Before y x → ¬P y := by
  obtain ⟨x,e⟩ := h
  induction x using (well d).induction with
  | h x ih =>
    by_cases g : ∃ y, Before y x ∧ P y
    · obtain ⟨y,a,b⟩ := g
      exact ih y a b
    exact ⟨x,e,fun y l t => g ⟨y,l,t⟩⟩

theorem incompatible {x y : Vec d} (b : ∀ p, Past f (j+1) p → Bounded p)
    (l : i < j) (e : Added f i x) (g : Added f j y)
    (m : ∀ z, Before z y → ¬Added f j z) : ¬Fits x y := by
  intro h
  obtain ⟨p,u,_,a⟩ := e
  obtain ⟨q,v,r,s⟩ := g
  have up : Span (Past f j) p :=
    liftSpan (fun _ ⟨k,w,t⟩ => ⟨k,by omega,t⟩) u
  let t := shift (gap y x) p
  have w : Span (Past f j) t := .mul _ up
  have mt : Span (Past f (j+1)) t :=
    liftSpan (fun _ ⟨k,w,t⟩ => ⟨k,by omega,t⟩) w
  have lt : Lead t y := by
    have z : plus (gap y x) x = y := funext (fun i => Nat.sub_add_cancel (h i))
    have u := shifted (a:=gap y x) a
    rw [z] at u
    exact u
  have n : ¬ Span (Past f j) (add q t) := fun z => r (recover z w)
  have z := Span.sum v mt
  obtain ⟨u,d⟩ := leading (finiteSpan b z) n
  exact m u (cancel s lt d) ⟨_,z,n,d⟩

theorem stabilizes {f : Nat → Poly d} (b : ∀ i, Bounded (f i)) :
    ∃ i, Span (Past f i) (f i) := by
  apply Classical.byContradiction
  intro h
  have t (i) : ∃ x, Added f i x := by
    have z : ¬Span (Past f i) (f i) := fun e => h ⟨i,e⟩
    obtain ⟨x,r⟩ := leading (b i) z
    exact ⟨x,_,.gen ⟨i,Nat.lt_succ_self _,rfl⟩,z,r⟩
  obtain ⟨g,m⟩ := Classical.axiomOfChoice (fun i => least _ (t i))
  obtain ⟨i,j,l,e⟩ := dickson d g
  exact incompatible (f:=f) (j:=j) (fun _ ⟨k,_,v⟩ => v ▸ b k) l (m i).1 (m j).1 (m j).2 e

theorem finiteBasis (G : Poly d → Prop) (h : ∀ p, G p → Bounded p) :
    ∃ l : List (Poly d), (∀ p ∈ l, G p) ∧
      ∀ p, G p → Span (fun q => q ∈ l) p := by
  apply Classical.byContradiction
  intro t
  let L := {s : List (Poly d) // ∀ p ∈ s, G p}
  have next (s : L) : ∃ p, G p ∧ ¬ Span (fun q => q ∈ s.val) p := by
    apply Classical.byContradiction
    intro m
    exact t ⟨s.val,s.property,fun p e => Classical.byContradiction (fun b => m ⟨p,e,b⟩)⟩
  let new := fun s => choose (next s)
  let grow := fun s : L => (⟨new s :: s.val,by
    intro p r
    rcases List.mem_cons.mp r with rfl|z
    · exact (choose_spec (next s)).1
    exact s.property _ z⟩ : L)
  let z : Nat → L := Nat.rec ⟨[],by simp⟩ (fun _ s => grow s)
  let f := fun i => new (z i)
  have cover {j i} (e : j < i) : f j ∈ (z i).val := by
    induction e with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  obtain ⟨i,w⟩ := stabilizes (f:=f) (fun j => h _ (choose_spec (next (z j))).1)
  apply (choose_spec (next (z i))).2
  refine liftSpan ?_ w
  rintro _ ⟨j,p,rfl⟩
  exact cover p

def mask (l : List (Vec d)) (p : Poly d) : Poly d :=
  fun v => if v ∈ l then p v else false

theorem masks (l : List (Vec d)) :
    ∃ L : List (Poly d), ∀ p, mask l p ∈ L := by
  induction l with
  | nil => exact ⟨[fun _ => false],fun _ => List.mem_singleton.mpr (funext (fun _ => by simp [mask]))⟩
  | cons a l ih =>
    obtain ⟨L,h⟩ := ih
    let set := fun (p : Poly d) b v => if v = a then b else p v
    refine ⟨L.flatMap (fun p => [set p true,set p false]),?_⟩
    intro p
    have e : mask (a::l) p = set (mask l p) (p a) := by
      funext v
      by_cases c : v = a <;> simp [mask,set,c]
    rw [e]
    exact List.mem_flatMap.mpr ⟨_,h p,by cases p a <;> simp⟩

theorem menus (d n) : Menus (Chain d n) := by
  constructor
  · intro k m f g a e r i l
    obtain ⟨s,t⟩ := r i (by omega)
    rw [← e i l]
    exact ⟨s,fun b => t (liftSpan (fun _ ⟨j,w,u⟩ => ⟨j,w,(e j (by omega)).trans u⟩) b)⟩
  intro i
  obtain ⟨l,h⟩ := boxes d (n+i)
  obtain ⟨L,u⟩ := masks l
  refine ⟨L,?_⟩
  intro k f a p
  have e : mask l (f i) = f i := by
    funext v
    unfold mask
    split
    · rfl
    next z =>
      cases y : f i v with
      | false => rfl
      | true => exact False.elim (z (h _ ((p _ a).1 v y)))
  exact e ▸ u (f i)

theorem exactRun (d n : Nat) :
    Peak (fun k => ∃ f, Chain d n k f) (run d n) := by
  apply finitePlay (menus d n) ⟨default,fun _ h => by omega⟩
  intro f h
  have g (i) := h (i+1) i (Nat.lt_succ_self i)
  obtain ⟨i,e⟩ := stabilizes (f:=f) (fun j => ⟨_,(g j).1⟩)
  exact (g i).2 e

def lone (x : Vec d) : Poly d := fun y => decide (y = x)

theorem divisor {x : Nat → Vec d} {p : Poly d} {m}
    (h : Span (Past (lone ∘ x) m) p) {y} (w : p y = true) :
    ∃ j < m, Fits (x j) y := by
  induction h generalizing y with
  | nil => contradiction
  | gen a =>
    obtain ⟨j,b,rfl⟩ := a
    obtain rfl : y = x j := of_decide_eq_true w
    exact ⟨_,b,fun _ => Nat.le_refl _⟩
  | sum _ _ a b => exact (support w).elim a b
  | mul v _ ih =>
    unfold shift at w
    split at w
    · obtain ⟨j,t,u⟩ := ih w
      exact ⟨j,t,fun i => Nat.le_trans (u i) (Nat.sub_le ..)⟩
    contradiction

theorem fromVectors (d n) : Vectors.run d n ≤ run d n := by
  obtain ⟨x,a,b⟩ := (Vectors.exactRun d n).1
  apply (exactRun d n).2
  refine ⟨lone ∘ x,?_⟩
  intro i v
  constructor
  · intro y e
    obtain rfl : y = x i := of_decide_eq_true e
    exact a i v
  intro g
  obtain ⟨j,t,l⟩ := divisor g (y:=x i) (decide_eq_true rfl)
  exact b j i t v l

end Ideals

theorem nineteenthLarge : 256 ≤ nineteenthEntry :=
  Nat.le_trans eighteenthLarge (Nat.le_of_lt nineteenthWins)

namespace PlotScale

theorem twentiethJump : unit nineteenthEntry < twentiethEntry :=
  Nat.lt_of_lt_of_le (Vectors.above _ (Nat.le_trans (by decide : 4 ≤ 256) nineteenthLarge))
    (Ideals.fromVectors _ _)

end PlotScale

theorem twentiethWins : nineteenthEntry < twentiethEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide : 4 ≤ 256) nineteenthLarge))
    PlotScale.twentiethJump

end
end TreeColors
