import CensusEnv

namespace Census
open Classical
noncomputable section
universe u v w

variable {I : Sorts.{u}} {F : Sorts.{v}} {G : Sorts.{w}} [Chart F] [Chart G]
variable {n k r : Nat} {e : Env I}

theorem Visible.ap {f : ∀ M, I M → F M → G M} {x : ∀ M, I M → F M}
    (s : Visible (F:=arrows F G) e f n) (t : Visible (F:=F) e x k) :
    Visible (F:=G) e (fun M i => f M i (x M i)) (max n k + 4) := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨d,h,w⟩ := t
  have g : algebra 0 action := free (by simp [atoms])
  refine ⟨_,climb (project (project
    (comb (wkAt (wkAt b)) (comb (wk (wkAt h)) g)))) (by omega),?_⟩
  intro M i z
  change (∃ y v, a M (e.tape M i) (v::e.line M i) ∧
    d M (e.tape M i) (y::e.line M i) ∧ action M (e.tape M i) (v::y::z::e.line M i)) ↔ _
  simp only [c,w,exists_eq_left]
  exact applied (F:=F) (G:=G) _ _ _ _ _

theorem Domain.any {p : ∀ M, more I F M → Prop} (w : Domain F k)
    (s : Screen (e.with F) p n) :
    Screen e (fun M i => ∃ x : F M, p M ⟨i,x⟩) (max k n + 1) := by
  obtain ⟨q,a,t⟩ := s
  refine ⟨_,project (comb (ground w) a),?_⟩
  intro M i
  constructor
  · rintro ⟨x,g,h⟩
    obtain ⟨y,rfl⟩ := (covers F _ _ _).mp g
    exact ⟨y,(t M ⟨i,y⟩).mp h⟩
  rintro ⟨y,h⟩
  exact ⟨_,(covers F _ _ _).mpr ⟨y,rfl⟩,(t M ⟨i,y⟩).mpr h⟩

theorem Domain.all {p : ∀ M, more I F M → Prop} (w : Domain F k)
    (s : Screen (e.with F) p n) :
    Screen e (fun M i => ∀ x : F M, p M ⟨i,x⟩) (max k n + 1) := by
  simpa only [not_exists,not_not] using (w.any s.neg).neg

theorem Domain.solves {p : ∀ M, more I F M → Prop} {a : ∀ M, I M → F M}
    (w : Domain F k) (h : Screen (e.with F) p n)
    (r : ∀ M i y, p M ⟨i,y⟩ ↔ a M i = y) : Visible (F:=F) e a (max k n) := by
  obtain ⟨q,b,t⟩ := h
  refine ⟨_,comb (ground w) b,?_⟩
  intro M i j
  constructor
  · rintro ⟨u,d⟩
    obtain ⟨y,rfl⟩ := (covers F _ _ _).mp u
    exact uniqueCoord.mpr ((r M i y).mp ((t M ⟨i,y⟩).mp d)).symm
  rintro rfl
  exact ⟨(covers F _ _ _).mpr ⟨_,rfl⟩,(t M ⟨_,_⟩).mpr ((r M _ _).mpr rfl)⟩

theorem Domain.abstract {g : ∀ M, more I F M → G M} (a : Domain F k) (b : Domain G r)
    (s : Visible (F:=G) (e.with F) g n) :
    Visible (F:=arrows F G) e (fun M i x => g M ⟨i,x⟩) (max (max k r) n + 5) := by
  obtain ⟨q,t,h⟩ := s
  have ac : algebra 0 action := free (by simp [atoms])
  have job := project (comb (roll (swap ac)) (roll (roll (wk t))))
  have nor := negate (project (comb (ground a) (negate job)))
  refine ⟨_,climb (comb (ground (a.arrow b)) nor) (by omega),?_⟩
  intro M i y
  let f := fun x : F M => g M ⟨i,x⟩
  have key (j : F M → G M) :
      opposite (extra (both (valid (axisOf F))
        (opposite (extra (both (rotate (exchange action)) (rotate (rotate (drop q))))))))
        M (e.tape M i) (putAt (F:=arrows F G) M j :: e.line M i) ↔ j = f := by
    constructor
    · intro l
      funext x
      apply Classical.byContradiction
      intro neq
      apply l
      refine ⟨_,(covers F _ _ _).mpr ⟨x,rfl⟩,?_⟩
      rintro ⟨v,u,p⟩
      have z := (applied (F:=F) (G:=G) j x v (e.tape M i) (e.line M i)).mp u
      exact neq (uniqueCoord.mp (z.symm.trans ((h M ⟨i,x⟩ v).mp p)))
    rintro rfl ⟨v,u,p⟩
    obtain ⟨x,rfl⟩ := (covers F _ _ _).mp u
    exact p ⟨_,(applied (F:=F) (G:=G) f x _ (e.tape M i) (e.line M i)).mpr rfl,
      (h M ⟨i,x⟩ _).mpr rfl⟩
  constructor
  · rintro ⟨u,l⟩
    obtain ⟨j,rfl⟩ := (covers (arrows F G) _ _ _).mp u
    exact uniqueCoord.mpr ((key j).mp l)
  rintro rfl
  exact ⟨(covers _ _ _ _).mpr ⟨f,rfl⟩,(key f).mpr rfl⟩

end
end Census
