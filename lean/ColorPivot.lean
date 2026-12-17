import ColorMatchBudget

namespace TreeColors
noncomputable section
namespace MatchBox
open Sign Rewrite

/-- A single replacement in arbitrary left and right contexts. -/
inductive Replace (D : List Duet.Tile) : Text → Text → Prop
  | step {p} (m : p ∈ D) (a b : Text) :
      Replace D (a ++ read p ++ b) (a ++ write p ++ b)

theorem inContext {D i x y} (p : Path (Replace D) i x y) (a b : Text) :
    Path (Replace D) i (a ++ x ++ b) (a ++ y ++ b) := by
  induction p with
  | stay => exact .stay
  | via h _ ih =>
    refine .via ?_ ih
    cases h with
    | step m u v => simpa only [List.append_assoc] using Replace.step m (a++u) (v++b)

theorem merge {D i j w x y z} (p : Path (Replace D) i w x)
    (q : Path (Replace D) j y z) : Path (Replace D) (i+j) (w++y) (x++z) := by
  have h := inContext p [] y
  have e := inContext q x []
  simp only [List.append_nil] at e
  exact chain h e

theorem unpack {a : Text} (h : none ∉ a) : ∃ x, a = tag x := by
  induction a with
  | nil => exact ⟨[],rfl⟩
  | cons b a ih =>
    obtain ⟨x,e⟩ := ih (fun p => h (List.mem_cons_of_mem _ p))
    cases b with
    | none => exact False.elim (h List.mem_cons_self)
    | some b => exact ⟨b::x,by rw [e]; rfl⟩

theorem splitState {x y : Duet.Board} (e : state x = state y) : x = y := by
  have cut {u v w z : Duet.Word} (h : tag u ++ none::tag w = tag v ++ none::tag z) :
      u = v ∧ w = z := by
    induction u generalizing v with
    | nil =>
      cases v with
      | nil =>
        have f : tag w = tag z := (List.cons.inj h).2
        have t := congrArg (List.map (fun a : Option Nat => a.getD 0)) f
        exact ⟨rfl,by simpa [tag,Function.comp_def] using t⟩
      | cons => cases h
    | cons a u ih =>
      cases v with
      | nil => cases h
      | cons b v =>
        have m : some a :: (tag u ++ none::tag w) = some b :: (tag v ++ none::tag z) := h
        obtain ⟨p,q⟩ := List.cons.inj m
        have r := ih q
        exact ⟨by rw [r.1,Option.some.inj p],r.2⟩
  have l := cut e
  exact Prod.ext (by simpa using congrArg List.reverse l.1) l.2

theorem atPivot {p s a b} (h : state s = a ++ read p ++ b) :
    ∃ u v, a = tag (List.reverse u) ∧ b = tag v := by
  have one (x) : (state x).count none = 1 := by
    have c (w) : (tag w).count none = 0 := List.count_eq_zero.mpr (by simp [tag])
    simp [state,c]
  have k := one s
  rw [h,List.count_append,List.count_append,show (read p).count none = 1 from one _] at k
  obtain ⟨u,e⟩ := unpack (a:=a) (List.count_eq_zero.mp (by omega))
  obtain ⟨v,f⟩ := unpack (a:=b) (List.count_eq_zero.mp (by omega))
  exact ⟨u.reverse,v,by rw [List.reverse_reverse];exact e,f⟩

theorem pad (a b u v : Duet.Word) :
    state (a++u,b++v) = tag u.reverse ++ state (a,b) ++ tag v := by
  simp [state,tag]

theorem extract {D s y} (e : Replace D (state s) y) :
    ∃ t, y = state t ∧ Duet.Move D s t := by
  generalize h : state s = x at e
  cases e with
  | @step p m a b =>
    obtain ⟨u,v,rfl,rfl⟩ := atPivot h
    have r := splitState (h.trans (pad _ _ _ _).symm)
    subst s
    exact ⟨_,(pad _ _ u v).symm,p,m,⟨u,rfl,rfl⟩,⟨v,rfl,rfl⟩⟩

theorem simulate {D s t k} (p : Path (Replace D) k (state s) (state t)) :
    Path (Duet.Move D) k s t := by
  generalize hu : state s = u at p
  generalize hv : state t = v at p
  induction p generalizing s with
  | stay =>
    have h := splitState (hu.trans hv.symm)
    subst s
    exact .stay
  | via h _ ih =>
    rw [← hu] at h
    obtain ⟨r,e,w⟩ := extract h
    exact .via w (ih e.symm hv)

end MatchBox

end
end TreeColors
