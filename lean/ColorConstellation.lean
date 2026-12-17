import ColorReserves

namespace TreeColors
open Classical
noncomputable section
namespace Powers
open Blocks

abbrev Zone (U : Collection) := {p : SetN // U p}

def remain (R : Nat → Nat → Prop) (p : SetN) (l : List Nat) : SetN :=
  fun y => p y ∧ ∀ x ∈ l, R x y

theorem infinite {n} {C : Dye} (b : ∀ x y, C x y < n) :
    ∃ s : Nat → Pair, ∃ c, (∀ i, 2 ≤ (s i).2) ∧
      ∀ i j, i < j → ∀ x ∈ points (n+i) (s i), ∀ y ∈ points (n+j) (s j), x < y ∧ C x y = c := by
  obtain ⟨U,u,r⟩ := rich
  have f (x) := fiber u (C x) (b x)
  obtain ⟨c,_,a⟩ := fiber u (fun x => choose (f x)) (fun x => (choose_spec (f x)).1)
  let R := fun x y => x < y ∧ C x y = c
  have g : U (fun x => U (R x)) := by
    apply u.up a
    intro x e
    have y := (choose_spec (f x)).2
    rw [e] at y
    exact u.meet (u.tail (x+1)) y
  have step (i : Nat) (p : Zone U) : ∃ q : Pair, 2 ≤ q.2 ∧
      (∀ x ∈ points (n+i) q, p.val x) ∧ U (remain R p.val (points (n+i) q)) := by
    obtain ⟨q,_,e,t⟩ := r _ (u.meet p.property g) (n+i)
    refine ⟨q,e,fun x h => (t x h).1,?_⟩
    have d : From U ((points (n+i) q).map R) := by
      intro v h
      obtain ⟨x,l,rfl⟩ := List.mem_map.mp h
      exact (t x l).2
    exact u.up (u.meet p.property (u.hit d))
      (fun y h => ⟨h.1,fun x v => h.2 _ (List.mem_map.mpr ⟨x,v,rfl⟩)⟩)
  let A : Nat → Zone U := Nat.rec ⟨fun _ => True,u.all (fun _ => trivial)⟩
    (fun i p => ⟨_,(choose_spec (step i p)).2.2⟩)
  let s := fun i => choose (step i (A i))
  have ok (i) : 2 ≤ (s i).2 ∧ ∀ x ∈ points (n+i) (s i), (A i).val x :=
    ⟨(choose_spec (step i _)).1,(choose_spec (step i _)).2.1⟩
  have down (i y) : (A (i+1)).val y →
      (A i).val y ∧ ∀ x ∈ points (n+i) (s i), R x y := fun h => h
  refine ⟨s,c,fun i => (ok i).1,?_⟩
  intro i j w x h y t
  have keep (v : i+1 ≤ j) : (A j).val y → (A (i+1)).val y := by
    clear w t
    induction v with
    | refl => exact id
    | step k ih => exact fun a => ih (down _ _ a).1
  exact (down i _ (keep w ((ok j).2 _ t))).2 _ h

def has (n N : Nat) (C : Ramsey.Paint) := present n N (fun x y => C [x,y])

theorem uniform {n} (p : 0 < n) : ∃ N, all n N := by
  have e : FiniteDye.Bad n (has n) 0 := by
    refine ⟨fun _ => 0,fun _ => p,?_⟩
    rintro ⟨s,c,h,_⟩
    exact Nat.not_lt_zero _ ((h 0 (by omega)).2 _ List.mem_cons_self)
  have lim (C : Ramsey.Paint) (h : ∀ w, C w < n) :
      ∃ b, ∃ W : List Alphabet.Word, ∀ M ≥ b, ∀ D : Ramsey.Paint,
        (∀ w ∈ W, C w = D w) → has n M D := by
    obtain ⟨s,c,a,o⟩ := infinite (C:=fun x y => C [x,y]) (fun _ _ => h _)
    let r := n+(s 0).1+2
    let L := (List.range r).flatMap (fun i => points (n+i) (s i))
    obtain ⟨b,u⟩ := Machine.boundOn L (fun x t => x = t) (fun _ _ _ a b => a.symm.trans b)
    have le (i) (w : i < r) (x) (m : x ∈ points (n+i) (s i)) : x ≤ b :=
      u _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr w,m⟩) _ rfl
    refine ⟨b+1,words (List.range (b+1)) 2,?_⟩
    intro M k D g
    refine ⟨s,c,fun i w => ⟨a i,fun x m => Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (le i w x m)) k⟩,?_⟩
    intro i j t w x l y m
    have v := o i j t x l y m
    have z : [x,y] ∈ words (List.range (b+1)) 2 := by
      have vx := le i (Nat.lt_trans t w) x l
      have vy := le j w y m
      exact wordsMem (Nat.le_refl _) (by simp;omega)
    exact ⟨v.1,(g _ z).symm.trans v.2⟩
  have v := FiniteDye.eventual p (has n) lim e
  refine ⟨peak (FiniteDye.Bad n (has n))+1,?_⟩
  intro D h
  apply Classical.byContradiction
  intro q
  let C := fun l : List Nat => D (l.getD 0 0) (l.getD 1 0)
  exact Nat.not_succ_le_self _ (v.2 _ ⟨C,fun _ => h _ _,q⟩)

theorem least {n} (p : 0 < n) : all n (size n) ∧ ∀ k, all n k → size n ≤ k :=
  minimumSpec (uniform p)

theorem obstruction {n} (p : 0 < n) : Ramsey.run n 2 n + 2^n < size n := by
  obtain ⟨C,b,o⟩ := (Ramsey.exactRun (n:=n) (by decide : 0 < 2) p).1
  obtain ⟨s,c,z,h⟩ := (least p).1 (fun x y => C [x,y]) (fun _ _ => b _)
  let k := n+(s 0).1+2
  have large (i) (w : i<k) : (s i).1 + 2^n < size n := by
    obtain ⟨a,g⟩ := z i w
    have d : (s i).1 + (s i).2^n ∈ points (n+i) (s i) := by
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),
        by rw [show n-1+1=n by omega]⟩)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_left a n) _) (g _ d)
  have sm (i) (w : i<k) : (s i).1 < size n := Nat.lt_of_le_of_lt
    (Nat.le_add_right ..) (large i w)
  let f := fun i => if i < k then (s i).1 else size n+i
  have ft (i) (a : i<k) : f i = (s i).1 := ite_eq_left a
  have m : Increases f := by
    intro i j t
    by_cases e : j < k
    · rw [ft _ (by omega),ft _ e]
      exact (h i j t e _ List.mem_cons_self _ List.mem_cons_self).1
    have w : f j = size n+j := ite_eq_right e
    rw [w]
    unfold f
    split
    next a => have l := sm i a;omega
    omega
  have l : Ramsey.demand n 2 f = k := by
    rw [Ramsey.demand,ft _ (by unfold k;omega)]
  apply Nat.lt_of_not_ge
  intro u
  apply o
  refine ⟨f,m,?_,c,?_⟩
  · rw [l,ft _ (by unfold k;omega)]
    have := large (k-1) (by unfold k;omega)
    omega
  intro g inc e
  rw [l] at e
  change g 1 < k at e
  have v := inc (by decide : 0 < 1)
  change C [f (g 0),f (g 1)] = c
  rw [ft _ (by omega),ft _ e]
  exact (h _ _ v e _ List.mem_cons_self _ List.mem_cons_self).2

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < size n := by
  have r := Reactor.payoff h
  have w := Vectors.lower n n
  have d := Ramsey.fromVector (n:=n) (by omega : 0 < n) (by decide : 2 ≤ 2)
  have f := Nat.lt_of_le_of_lt (Nat.le_add_right ..) (obstruction (by omega : 0 < n))
  omega

end Powers

theorem fortyNinthLarge : 256 ≤ fortyNinthEntry :=
  Nat.le_trans fortyEighthLarge (Nat.le_of_lt fortyNinthWins)

namespace PlotScale
theorem fiftiethJump : unit fortyNinthEntry < fiftiethEntry :=
  Powers.lower (Nat.le_trans (by decide) fortyNinthLarge)
end PlotScale

theorem fiftiethWins : fortyNinthEntry < fiftiethEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) fortyNinthLarge)) PlotScale.fiftiethJump

end
end TreeColors
