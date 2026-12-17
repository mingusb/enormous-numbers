import ColorIdealPoint

namespace TreeColors
open Classical
noncomputable section
namespace Stone
open Maximal Alphabet

def translate (S : Region) (V : Point) : Region :=
  fun W => ∃ U, S U ∧ prod U V = W
def fiber (V W : Point) : Point :=
  fun p => ∃ q, W q ∧ p = fun x => V (fun y => q (x++y))

variable {U V W : Point} {A B S : Region}
theorem fiberEq (u : Pure U) (v : Pure V) (w : Pure W) :
    Sub (fiber V W) U ↔ prod U V = W := by
  constructor
  · exact fun e => (w.eq (u.prod v) (fun p t => e ⟨p,t,rfl⟩)).symm
  rintro e _ ⟨q,t,rfl⟩
  show prod U V q
  rwa [e]

theorem Compact.translate (s : Compact S) (v : Pure V) :
    Compact (Stone.translate S V) := by
  obtain ⟨A,a⟩ := s.some
  refine ⟨⟨_,A,a,rfl⟩,?_,?_⟩
  · rintro _ ⟨U,u,rfl⟩
    exact (s.pure u).prod v
  intro W w
  let F := fun p => must S p ∨ fiber V W p
  have j : jointly F := by
    intro l h
    have witness : ∃ q, W q ∧ ∀ U, S U → prod U V q → U (allOf l) := by
      induction l with
      | nil =>
        exact ⟨fun _ => True,w.1.all (fun _ => trivial),
          fun _ t _ => (s.pure t).all (by simp [allOf])⟩
      | cons p l ih =>
        obtain ⟨q,y,z⟩ := ih (fun _ t => h _ (List.mem_cons_of_mem _ t))
        have one : ∃ r, W r ∧ ∀ U, S U → prod U V r → U p := by
          rcases h p List.mem_cons_self with e|⟨r,u,rfl⟩
          · exact ⟨fun _ => True,w.1.all (fun _ => trivial),fun _ t _ => e _ t⟩
          exact ⟨r,u,fun _ _ d => d⟩
        obtain ⟨r,i,m⟩ := one
        refine ⟨andP r q,w.1.meet i y,?_⟩
        intro U u e
        have k := (s.pure u).prod v
        have x := m _ u (k.up e (fun _ c => c.1))
        have b := z _ u (k.up e (fun _ c => c.2))
        exact (s.pure u).up ((s.pure u).meet x b)
          (fun _ d => List.forall_mem_cons.mpr ⟨d.1,d.2⟩)
    obtain ⟨q,a,t⟩ := witness
    apply Classical.byContradiction
    intro e
    apply w.1.clean a
    apply w.2
    rintro _ ⟨U,b,rfl⟩
    exact ((s.pure b).prod v).compl (fun d => e ((s.pure b).some (t _ b d)))
  obtain ⟨U,u,g⟩ := extend j
  exact ⟨U,s.closed ⟨u,fun _ t => g (.inl t)⟩,
    (fiberEq u v w.1).mp (fun _ t => g (.inr t))⟩

theorem rightPart (s : Part B S) (v : S V) : Part B (translate S V) := by
  refine ⟨s.1.translate (s.1.pure v),?_⟩
  rintro U _ h ⟨W,w,rfl⟩
  have a : S U ∨ B U := by
    rcases h with ⟨X,x,rfl⟩|q
    · exact .inl (s.2 (.inl x) v)
    exact .inr q
  exact ⟨prod U W,s.2 a w,assoc ..⟩

theorem idempotent (s : Compact S)
    (m : ∀ {U V}, S U → S V → S (prod U V)) :
    ∃ U, S U ∧ prod U U = U := by
  let B : Region := fun _ => False
  have t : Part B S := ⟨s,fun {_ _} q => m (q.resolve_right id)⟩
  obtain ⟨A,a,r,b⟩ := smallest t
  obtain ⟨V,v⟩ := a.1.some
  obtain ⟨M,f,h⟩ := b _ (rightPart a v)
    (by rintro _ ⟨_,u,rfl⟩; exact a.2 (.inl u) v) v
  have z := a.1.pure v
  have y {U} (e : A U) := fiberEq (a.1.pure e) z z
  have g : Part B (Restrict A (fiber V V)) := by
    refine ⟨a.1.restrict f ((y f).mpr h),?_⟩
    intro U W e k
    have i := e.resolve_right id
    have o := a.2 (.inl i.1) k.1
    exact ⟨o,(y o).mpr (by rw [assoc,(y k.1).mp k.2,(y i.1).mp i.2])⟩
  exact ⟨V,r v,(y v).mp (b _ g (fun _ i => i.1) v).2⟩

end Stone

end
end TreeColors
