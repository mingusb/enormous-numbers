import FusionBinding

namespace Fusion
open Classical
noncomputable section
universe i u v w z
variable {I : Type i} {s : Lab I} {A : Type u} {B : Type v} {C : Type w} {D : Type z}
  [Vessel A] [Vessel B] [Vessel C] [Vessel D] {k m n j : Nat}

variable {p q : I → Prop} {x y : I → A}

theorem compare (x y : A) : same (jar x) (jar y) = jar (x=y) := by
  change truth (jar x = jar y) = truth _
  exact congrArg truth (propext ⟨jar_inj,congrArg jar⟩)

theorem Hit.test (a : Hit s x n) (b : Hit s y m) :
    Hit s (fun i => x i = y i) (max n m+1) :=
  Seen.change (Seen.join a b in0_12) fun i => compare (x i) (y i)

theorem logical (p : Prop) : jar p = truth True ↔ p :=
  ⟨fun h => of_eq_true (jar_inj (y:=True) h),fun h => congrArg jar (eq_true h)⟩

theorem Hit.neg (a : Hit s p n) : Hit s (fun i => ¬p i) (n+1) :=
  Seen.change (Seen.turn a in0_11) fun i => congrArg truth (propext (not_congr (logical (p i))))

theorem choiceTest (p : Prop) [Decidable p] (u v : A) :
    decideAt (jar p) (.pair (jar u) (jar v)) = jar (if p then u else v) := by
  rw [decideAt]
  split
  · next h => rw [ite_eq_left ((logical _).mp h)]
  · next h => rw [ite_eq_right (mt (logical _).mpr h)]

theorem Hit.choose (a : Hit s p n) (b : Hit s x m) (c : Hit s y k)
    [e : ∀ i, Decidable (p i)] :
    Hit s (fun i => if p i then x i else y i) (max n (max m k+1)+1) :=
  Seen.change (Seen.join a (Seen.join b c in0_2) in0_13)
    (fun i => choiceTest (p i) (x i) (y i))

theorem Hit.yes (s : Lab I) : Hit s (fun _ => True) 1 := (supplied in0_10).use s
theorem Hit.no (s : Lab I) : Hit s (fun _ => False) 2 :=
  (Hit.yes s).neg.eqn fun _ => propext ⟨fun h => h trivial,False.elim⟩

theorem Hit.both (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i ∧ q i) (max n (max m 2+1)+1) := by
  refine (a.choose b (Hit.no s)).eqn ?_
  intro i
  by_cases h : p i <;> simp [h]

theorem Hit.either (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i ∨ q i) (max n (max 1 m+1)+1) := by
  refine (a.choose (Hit.yes s) b).eqn ?_
  intro i
  by_cases h : p i <;> simp [h]

theorem Hit.imp (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i → q i) (max n (max m 1+1)+1) := by
  refine (a.choose b (Hit.yes s)).eqn ?_
  intro i
  by_cases h : p i <;> simp [h]

theorem Hit.iff (a : Hit s p n) (b : Hit s q m) :
    Hit s (fun i => p i ↔ q i) (max n m+1) :=
  (a.test b).eqn fun _ => propext ⟨fun h => iff_of_eq h,propext⟩

theorem reacts {b : I × A → Prop} {v : Particle}
    (h : ∀ i, v ((push s A).feed i) = jar (b i)) (i : I) (x : Bin A) :
    v (Dot.point x :: s.feed i) = truth True ↔ b (i,get A x) := by
  have y := h (i,get A x)
  change v (Dot.point (put (get A x)) :: s.feed i) = jar (b (i,get A x)) at y
  rw [put_forth] at y
  rw [y,logical]

theorem Domain.all (a : Domain A k) {b : I × A → Prop} (h : Hit (push s A) b n) :
    Hit s (fun i => ∀ x, b (i,x)) (max k n+1) := by
  obtain ⟨w,r,d⟩ := a.use s
  obtain ⟨v,t,c⟩ := h
  refine ⟨_,collides in0_14 r t,?_⟩
  intro i
  rw [every,d]
  apply congrArg truth
  apply propext
  refine ⟨fun f x => ?_,fun g x => (reacts c i x).mpr (g _)⟩
  have e := (reacts c i _).mp (f (put x))
  rwa [put_back] at e

theorem Domain.some (a : Domain A k) {b : I × A → Prop} (h : Hit (push s A) b n) :
    Hit s (fun i => ∃ x, b (i,x)) (max k (n+1)+1+1) :=
  (a.all h.neg).neg.eqn (fun _ => propext (Classical.not_forall_not))

theorem Domain.solve (a : Domain A k) {b : I × A → Prop} (h : Hit (push s A) b n)
    {out : I → A} (spec : ∀ i x, b (i,x) ↔ x = out i) :
    Hit s out (max k n+1) := by
  obtain ⟨w,r,d⟩ := a.use s
  obtain ⟨v,t,c⟩ := h
  refine ⟨_,collides in0_15 r t,?_⟩
  intro i
  rw [singleton,d]
  have e : ∃ x : Bin A, v (Dot.point x :: s.feed i) = truth True :=
    ⟨put (out i),(reacts c i _).mpr ((spec _ _).mpr (put_back _))⟩
  change (if h : ∃ x : Bin A, v (Dot.point x :: s.feed i) = truth True
    then Dot.point (Classical.choose h) else .blank) = _
  rw [dite_eq_left e]
  have l := (spec _ _).mp ((reacts c i _).mp (choose_spec e))
  exact congrArg (@Dot.point (Bin A)) ((put_forth _).symm.trans (congrArg put l))

end
end Fusion
