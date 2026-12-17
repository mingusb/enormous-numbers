import CensusAtom

namespace Census
open Classical
noncomputable section
universe u v

variable {I : Sorts.{u}} {F : Type 2 → Type v} [Chart F]
variable {n k : Nat} {e : Env I}

theorem Visible.nil (h : Domain F n) (e : Env I) :
    Visible (F:=series F) e (fun _ _ => []) (n+1) := by
  have a : algebra 0 emptyList := free (by simp [atoms])
  refine ⟨_,climb (comb (ground h.list) a) (by omega),?_⟩
  intro M i y
  constructor
  · rintro ⟨u,b,t,w⟩
    have eq := (List.cons.inj w).1
    obtain ⟨x,rfl⟩ := (covers _ _ _ _).mp u
    have r : Axis.series (axisOf F) = Axis.series b := (Sigma.mk.inj eq).1
    obtain rfl := Axis.series.inj r
    exact eq
  rintro rfl
  exact ⟨(covers _ _ _ _).mpr ⟨[],rfl⟩,_,_,rfl⟩

theorem joined {M} (x : F M) (s : List (F M)) (z : Coord M) (t l) :
    joins M t (putAt (F:=F) M x :: putAt (F:=series F) M s :: z :: l) ↔
    z = putAt (F:=series F) M (x::s) := by
  constructor
  · rintro ⟨_,_,_,_,w,a,v,u,f,g,h⟩
    obtain ⟨p,w⟩ := List.cons.inj w
    obtain ⟨q,w⟩ := List.cons.inj w
    obtain ⟨b,_⟩ := List.cons.inj w
    obtain rfl := (Sigma.mk.inj (p.trans f)).1
    have e1 : Chart.en M x = v := eq_of_heq (Sigma.mk.inj (p.trans f)).2
    have e2 : List.map (Chart.en M) s = u := eq_of_heq (Sigma.mk.inj (q.trans g)).2
    subst v u
    exact b.trans h
  rintro rfl
  exact ⟨_,_,_,_,rfl,_,_,_,rfl,rfl,rfl⟩

theorem Visible.cons {x : ∀ M, I M → F M} {s : ∀ M, I M → List (F M)}
    (a : Visible (F:=F) e x n) (b : Visible (F:=series F) e s k) :
    Visible (F:=series F) e (fun M i => x M i :: s M i) (max n k + 4) := by
  obtain ⟨f,g,h⟩ := a
  obtain ⟨p,q,r⟩ := b
  have u : algebra 0 joins := free (by simp [atoms])
  refine ⟨_,climb (project (project (comb (wkAt (wkAt g))
    (comb (wk (wkAt q)) u)))) (by omega),?_⟩
  intro M i z
  change (∃ y v, f M (e.tape M i) (v::e.line M i) ∧
    p M (e.tape M i) (y::e.line M i) ∧ joins M (e.tape M i) (v::y::z::e.line M i)) ↔ _
  simp only [h,r,exists_eq_left]
  exact joined _ _ _ _ _

end
end Census
