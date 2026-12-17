import CensusLogic

namespace Census
open Classical
noncomputable section
universe u v w

variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k r : Nat} {e : Env I}

theorem Visible.ite {p : ∀ M, I M → Prop} [∀ M i, Decidable (p M i)]
    {x y : ∀ M, I M → F M}
    (a : Viewed e p n) (b : Visible (F:=F) e x k) (c : Visible (F:=F) e y r) :
    Visible (F:=F) e (fun M i => if p M i then x M i else y M i) (max (n+2) (max k r)) := by
  obtain ⟨q,t,h⟩ := a.screen
  obtain ⟨_,u,l⟩ := b
  obtain ⟨_,v,j⟩ := c
  have g := negate (comb (negate (comb (wk t) u)) (negate (comb (negate (wk t)) v)))
  refine ⟨_,climb g (by omega),?_⟩
  intro M i z
  change (¬ (¬ (q M (e.tape M i) (e.line M i) ∧ _) ∧ ¬(¬q M (e.tape M i) (e.line M i) ∧ _))) ↔ _
  by_cases s : p M i <;> simp [h,s,l,j]

theorem Visible.zero (e : Env I) :
    Visible (F:=constant Nat) e (fun _ _ => 0) 0 := by
  refine ⟨origin,free (by simp [atoms]),?_⟩
  intro M i y
  change (∃ r, y :: e.line M i = putAt (F:=constant Nat) M 0 :: r) ↔ _
  simp

theorem Visible.trueVal (e : Env I) : Viewed e (fun _ _ => True) 0 := by
  refine ⟨sign,free (by simp [atoms]),?_⟩
  intro M i y
  change (∃ r, y :: e.line M i = putAt (F:=constant Prop) M True :: r) ↔ _
  simp

theorem Visible.via {x : ∀ M, I M → F M} {c : Column} {f : ∀ M, F M → G M}
    (b : Visible (F:=F) e x n) (a : algebra 0 c)
    (w : ∀ M y z t l, c M t (putAt (F:=F) M y :: z :: l) ↔ z = putAt (F:=G) M (f M y)) :
    Visible (F:=G) e (fun M i => f M (x M i)) (n+2) := by
  obtain ⟨q,m,p⟩ := b
  refine ⟨_,climb (project (comb (wkAt m) a)) (by omega),?_⟩
  intro M i z
  change (∃ y, q M (e.tape M i) (y :: e.line M i) ∧
    c M (e.tape M i) (y :: z :: e.line M i)) ↔ _
  simp only [p,exists_eq_left,w]

theorem Visible.succ {x} (s : Visible (F:=constant Nat) e x n) :
    Visible (F:=constant Nat) e (fun M i => (x M i).succ) (n+2) := by
  apply s.via (f:=fun _ => Nat.succ) (c:=successor) (free (by simp [atoms]))
  intro M y z t l
  change (∃ a b r, _ = a::b::r ∧ ∃ i, a = putAt (F:=constant Nat) M i ∧
    b = putAt (F:=constant Nat) M (i+1)) ↔ _
  simp [and_assoc,uniqueCoord]

theorem Visible.nat (m : Nat) (e : Env I) :
    Visible (F:=constant Nat) e (fun _ _ => m) (2*m) := by
  induction m with
  | zero => exact .zero _
  | succ m ih => rw [Nat.mul_succ]; exact ih.succ

theorem Visible.bit {x} (s : Visible (F:=constant Nat) e x n) :
    Viewed e (fun M i => e.tape M i (x M i) = true) (n+2) := by
  obtain ⟨q,u,h⟩ := s
  have act : algebra 0 bitAt := free (by simp [atoms])
  apply Screen.view
  refine ⟨_,climb (project (comb u act)) (by omega),?_⟩
  intro M i
  have eq (n) : bitAt M (e.tape M i) (putAt (F:=constant Nat) M n :: e.line M i) ↔
      e.tape M i n = true := by
    change (∃ a r, _ = putAt (F:=constant Nat) M a :: r ∧ _) ↔ _
    simp [uniqueCoord]
  simp only [extra,both,h,exists_eq_left,eq]

theorem Visible.base {x} (s : Visible (F:=constant Element) e x n) :
    Visible (F:=constant Type) e (fun M i => (x M i).1) (n+2) := by
  apply s.via (f:=fun _ y => y.1) (c:=baseOf) (free (by simp [atoms]))
  intro M y z t l
  change (∃ a b r, _ = a::b::r ∧ ∃ i, a = putAt (F:=constant Element) M i ∧
    b = putAt (F:=constant Type) M i.1) ↔ _
  simp [and_assoc,uniqueCoord]

theorem Visible.fiber {x} (s : Visible (F:=constant Member) e x n) :
    Visible (F:=constant (Type 1)) e (fun M i => (x M i).1) (n+2) := by
  apply s.via (f:=fun _ y => y.1) (c:=fiberOf) (free (by simp [atoms]))
  intro M y z t l
  change (∃ a b r, _ = a::b::r ∧ ∃ i, a = putAt (F:=constant Member) M i ∧
    b = putAt (F:=constant (Type 1)) M i.1) ↔ _
  simp [and_assoc,uniqueCoord]

end
end Census
