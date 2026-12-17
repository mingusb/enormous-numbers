import CensusAbstract

namespace Census
open Classical
noncomputable section
universe u v w

variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k r : Nat} {e : Env I}
variable {p q : ∀ M, I M → Prop}
abbrev Viewed (e : Env I) (p : ∀ M, I M → Prop) (d : Nat) :=
  Visible (F:=constant Prop) e p d

theorem Screen.congr (a : Screen e p n) (w : ∀ M i, p M i ↔ q M i) : Screen e q n := by
  obtain ⟨t,d,j⟩ := a
  exact ⟨_,d,fun M i => (j M i).trans (w M i)⟩
theorem Visible.congr {x y : ∀ M, I M → F M} (a : Visible (F:=F) e x n)
    (w : ∀ M i, x M i = y M i) : Visible (F:=F) e y n := by
  rw [← funext fun M => funext (w M)]
  exact a

theorem Screen.or (a : Screen e p n) (b : Screen e q k) :
    Screen e (fun M i => p M i ∨ q M i) (max n k) :=
  (a.neg.and b.neg).neg.congr fun M i => by
    constructor
    · intro h; by_cases t : p M i
      · exact .inl t
      exact .inr (by apply Classical.byContradiction; exact fun g => h ⟨t,g⟩)
    exact fun s t => s.elim t.1 t.2

theorem Screen.imp (a : Screen e p n) (b : Screen e q k) :
    Screen e (fun M i => p M i → q M i) (max n k) :=
  (a.and b.neg).neg.congr fun _ _ => by simp

theorem Screen.iff (a : Screen e p n) (b : Screen e q k) :
    Screen e (fun M i => p M i ↔ q M i) (max n k) := by
  have l := (a.imp b).and (b.imp a)
  rw [Nat.max_comm k n,Nat.max_self] at l
  exact l.congr fun _ _ => iff_iff_implies_and_implies.symm

theorem readsSign (M p z l) :
    sign M z (putAt (F:=constant Prop) M p :: l) ↔ p := by
  change (∃ r, putAt (F:=constant Prop) M p :: l =
    putAt (F:=constant Prop) M True :: r) ↔ p
  simp [uniqueCoord]

theorem Screen.view (a : Screen e p n) : Viewed e p (n+1) := by
  have act : Screen (e.with (constant Prop)) (fun _ i => i.2) 0 :=
    ⟨_,free (p:=sign) (by simp [atoms]),fun _ _ => readsSign _ _ _ _⟩
  have t := Domain.truth.solves (a:=p) ((a.under Domain.truth).iff act)
    (fun _ _ _ => ⟨propext,fun h => h ▸ Iff.rfl⟩)
  exact t.grow (by omega)

theorem Visible.screen (a : Viewed e p n) : Screen e p (n+1) := by
  obtain ⟨t,h,v⟩ := a
  have act : algebra 0 sign := free (by simp [atoms])
  refine ⟨_,climb (project (comb h act)) (by omega),?_⟩
  intro M i
  simp only [extra,both,v,exists_eq_left,readsSign]

theorem Domain.solve {g : ∀ M, more I F M → Prop} {a : ∀ M, I M → F M}
    (w : Domain F k) (h : Viewed (e.with F) g n)
    (r : ∀ M i y, g M ⟨i,y⟩ ↔ a M i = y) :
    Visible (F:=F) e a (max k (n+1)) :=
  w.solves h.screen r

theorem Domain.every {g : ∀ M, more I F M → Prop} (w : Domain F k)
    (h : Viewed (e.with F) g n) :
    Viewed e (fun M i => ∀ x : F M, g M ⟨i,x⟩) (max k (n+1)+2) :=
  (w.all h.screen).view

theorem Domain.some {g : ∀ M, more I F M → Prop} (w : Domain F k)
    (h : Viewed (e.with F) g n) :
    Viewed e (fun M i => ∃ x : F M, g M ⟨i,x⟩) (max k (n+1)+2) :=
  (w.any h.screen).view

theorem Visible.test {x y : ∀ M, I M → F M} (a : Visible (F:=F) e x n)
    (b : Visible (F:=F) e y k) : Viewed e (fun M i => x M i = y M i) (max n k+2) :=
  (a.is b).view

theorem Visible.neg (a : Viewed e p n) : Viewed e (fun M i => ¬p M i) (n+2) :=
  a.screen.neg.view

theorem Visible.and (a : Viewed e p n) (b : Viewed e q k) :
    Viewed e (fun M i => p M i ∧ q M i) (max (n+1) (k+1) + 1) :=
  (a.screen.and b.screen).view

theorem Visible.or (a : Viewed e p n) (b : Viewed e q k) :
    Viewed e (fun M i => p M i ∨ q M i) (max (n+1) (k+1) + 1) :=
  (a.screen.or b.screen).view

theorem Visible.imp (a : Viewed e p n) (b : Viewed e q k) :
    Viewed e (fun M i => p M i → q M i) (max (n+1) (k+1) + 1) :=
  (a.screen.imp b.screen).view

theorem Visible.iff (a : Viewed e p n) (b : Viewed e q k) :
    Viewed e (fun M i => p M i ↔ q M i) (max (n+1) (k+1) + 1) :=
  (a.screen.iff b.screen).view

end
end Census
