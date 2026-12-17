import CensusCharts

namespace Census
open Classical
noncomputable section
universe u v w

structure Env (I : Sorts.{u}) where
  tape : ∀ M, I M → Tape
  line : ∀ M, I M → List (Coord M)

def empty : Env (constant Tape) := ⟨fun _ => id,fun _ _ => []⟩
abbrev more (I : Sorts.{u}) (F : Sorts.{v}) := fun M => PProd (I M) (F M)

variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k : Nat} {e : Env I}

def Env.with (e : Env I) (F : Sorts.{v}) [Chart F] : Env (more I F) :=
  ⟨fun M i => e.tape M i.1,fun M i => putAt (F:=F) M i.2 :: e.line M i.1⟩

def Screen (e : Env I) (p : ∀ M, I M → Prop) (n : Nat) :=
  ∃ q, algebra n q ∧ ∀ M i, q M (e.tape M i) (e.line M i) ↔ p M i

def Domain (F : Sorts.{v}) [Chart F] (n : Nat) := axisOf F ∈ axes n

def Visible (e : Env I) {F : Sorts.{v}} [Chart F] (a : ∀ M, I M → F M) (n : Nat) :=
  ∃ q, algebra n q ∧ ∀ M i y, q M (e.tape M i) (y :: e.line M i) ↔ y = putAt (F:=F) M (a M i)

theorem Domain.raise (h : Domain F n) (l : n ≤ k) : Domain F k := by
  induction l with
  | refl => exact h
  | step _ ih => exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem Domain.arrow (f : Domain F n) (g : Domain G k) :
    Domain (arrows F G) (max n k + 1) :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,f.raise (Nat.le_max_left _ _),List.mem_map_of_mem (g.raise (Nat.le_max_right _ _))⟩)

theorem Domain.list {H : Type 2 → Type v} [Chart H] (f : Domain H n) :
    Domain (series H) (n+1) :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem f))

theorem Domain.num : Domain (constant Nat) 0 := by unfold Domain; decide
theorem Domain.truth : Domain (constant Prop) 0 := by unfold Domain; decide
theorem Domain.obj : Domain points 0 := by unfold Domain; decide
theorem Domain.fam : Domain (constant Type) 0 := by unfold Domain; decide
theorem Domain.element : Domain (constant Element) 0 := by unfold Domain; decide
theorem Domain.index : Domain (constant (Type 1)) 0 := by unfold Domain; decide
theorem Domain.member : Domain (constant Member) 0 := by unfold Domain; decide

theorem comb {p q} (a : algebra n p) (b : algebra k q) :
    algebra (max n k) (both p q) := by
  have g := climb a (Nat.le_max_left n k)
  have h := climb b (Nat.le_max_right n k)
  rw [closed] at g h ⊢
  exact fun _ _ _ _ _ _ b => and_congr (g _ _ _ _ _ _ b) (h _ _ _ _ _ _ b)

theorem wk {p} (a : algebra n p) : algebra (n+1) (drop p) :=
  shift a (by simp [operations])
theorem wkAt {p} (a : algebra n p) : algebra (n+1) (skip p) :=
  shift a (by simp [operations])
theorem swap {p} (a : algebra n p) : algebra (n+1) (exchange p) :=
  shift a (by simp [operations])
theorem roll {p} (a : algebra n p) : algebra (n+1) (rotate p) :=
  shift a (by simp [operations])
theorem project {p} (a : algebra n p) : algebra (n+1) (extra p) :=
  shift a (by simp [operations])

variable {p r : ∀ M, I M → Prop} {a b : ∀ M, I M → F M}

theorem Screen.neg (s : Screen e p n) : Screen e (fun M i => ¬p M i) n := by
  obtain ⟨q,t,h⟩ := s
  exact ⟨_,negate t,fun M i => not_congr (h M i)⟩

theorem Screen.and (s : Screen e p n) (t : Screen e r k) :
    Screen e (fun M i => p M i ∧ r M i) (max n k) := by
  obtain ⟨_,q,f⟩ := s
  obtain ⟨_,u,g⟩ := t
  exact ⟨_,comb q u,fun M i => and_congr (f M i) (g M i)⟩

theorem Screen.grow (s : Screen e p n) (h : n ≤ k) : Screen e p k := by
  obtain ⟨_,t,u⟩ := s
  exact ⟨_,climb t h,u⟩

theorem Visible.grow (s : Visible (F:=F) e a n) (h : n ≤ k) : Visible (F:=F) e a k := by
  obtain ⟨_,t,u⟩ := s
  exact ⟨_,climb t h,u⟩

theorem Screen.under (s : Screen e p n) (_a : Domain F k) :
    Screen (e.with F) (fun M j => p M j.1) (n+1) := by
  obtain ⟨_,h,t⟩ := s
  exact ⟨_,wk h,fun M i => t M i.1⟩

theorem Visible.under (s : Visible (F:=F) e a n) (_b : Domain G k) :
    Visible (F:=F) (e.with G) (fun M j => a M j.1) (n+1) := by
  obtain ⟨_,h,t⟩ := s
  exact ⟨_,wkAt h,fun M i y => t M i.1 y⟩

theorem Domain.last (_h : Domain F k) (e : Env I) :
    Visible (F:=F) (e.with F) (fun _ i => i.2) 0 := by
  refine ⟨equation,free List.mem_cons_self,?_⟩
  intro M i x
  change (∃ _ _ _, x :: putAt (F:=F) M i.2 :: e.line M i.1 = _ ∧ _) ↔ _
  simp [eq_comm]

theorem Visible.is (s : Visible (F:=F) e a n) (t : Visible (F:=F) e b k) :
    Screen e (fun M i => a M i = b M i) (max n k + 1) := by
  obtain ⟨x,g,f⟩ := s
  obtain ⟨y,h,q⟩ := t
  refine ⟨_,project (comb g h),?_⟩
  intro M i
  simp only [extra,both,f,q,exists_eq_left,uniqueCoord]

end
end Census
