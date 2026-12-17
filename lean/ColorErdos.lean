import ColorPosition

namespace TreeColors
open Classical
noncomputable section
namespace Positions
open Blocks

variable {A : Type} {U : Collection} {k : Nat} {I : Mask} {C : Word → A}
    {L : Tests} {l w v : Word} {t b : Nat}

theorem either (h : part (k+1) (t::l) w) :
    part (k+1) l w ∨ ∃ v, w = t::v ∧ part k l v := by
  obtain ⟨g,f⟩ := h
  rcases List.sublist_cons_iff.mp g with q|⟨v,rfl,r⟩
  · exact .inl ⟨q,f⟩
  exact .inr ⟨v,rfl,r,Nat.succ.inj f⟩

theorem down (h : part (k+1) l (b::v)) : part k l v :=
  ⟨(List.tail_sublist _).trans h.1,Nat.succ.inj h.2⟩

theorem compare (u : Ultra U) (q : Ready U k I (limit U C) (lift U C L) l)
    (g : Ready U (k+1) (picked U C k I) C L l) (a : Offer U k C L l t)
    (f : part k l w) (e : part (k+1) l (b::v)) :
    C (t::w) = C (b::v) ↔ same (k+1) (picked U C k I) (t::w) (b::v) := by
  have j := down e
  have ne := Nat.ne_of_gt (a.fresh b (e.1.subset List.mem_cons_self))
  have r := q.flags v j _ List.mem_cons_self
  have p := q.flags w f _ List.mem_cons_self
  rw [a.old _ _ f e,picked,heads,← q.colors w v f j,limit,limit,signature u]
  constructor
  · intro m
    have d := p.mp ⟨C (b::v),m⟩
    have z := g.kept b v e (r.mpr d)
    exact ⟨fun n => False.elim (n d),u.up (u.meet m z) (fun _ h => h.1.trans h.2.symm)⟩
  rintro ⟨h,z⟩
  have d : vote U k (steady U C) := by
    apply Classical.byContradiction
    exact fun n => ne (h n)
  have m := g.kept b v e (r.mpr d)
  exact u.up (u.meet z m) (fun _ h => h.1.trans h.2)

theorem append (u : Ultra U) (q : Ready U k I (limit U C) (lift U C L) l)
    (g : Ready U (k+1) (picked U C k I) C L l) (a : Offer U k C L l t) :
    Ready U (k+1) (picked U C k I) C L (t::l) := by
  have mix (w v) (f : part k l w) (e : part (k+1) l v) :
      C (t::w) = C v ↔ same (k+1) (picked U C k I) (t::w) v := by
    cases v with
    | nil => have := e.2; simp at this
    | cons b v => exact compare u q g a f e
  constructor
  · intro w v f e
    rcases either f with p|⟨w,rfl,r⟩ <;> rcases either e with h|⟨v,rfl,s⟩
    · exact g.colors w v p h
    · exact ⟨fun b => symmetric ((mix _ _ s p).mp b.symm),
        fun b => ((mix _ _ s p).mpr (symmetric b)).symm⟩
    · exact mix _ _ r h
    rw [a.sync _ _ r s,q.colors w v r s,picked,heads]
    simp
  · intro w f P e
    rcases either f with p|⟨w,rfl,r⟩
    · exact g.flags w p P e
    exact (a.flags w r P e).trans
      (q.flags w r _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,e,rfl⟩)))
  intro b w e
  rcases either e with p|⟨v,d,s⟩
  · exact g.kept b w p
  cases d
  exact a.actual _ s

def Tree (U : Collection) (G : Word → Prop) :=
  G [] ∧ ∀ l, G l → U (fun t => G (t::l) ∧ ∀ b ∈ l, t > b)

theorem erdosRado (u : Ultra U) (k) (C : Word → A) (L) :
    ∃ I G, Tree U G ∧ ∀ l, G l → Ready U k I C L l := by
  induction k generalizing A L with
  | zero =>
    refine ⟨fun _ => False,fun _ => True,⟨trivial,?_⟩,?_⟩
    · intro l _
      exact u.up (allOf u l (fun b t => t>b) (fun b _ => u.tail (b+1)))
        (fun _ a => ⟨trivial,a⟩)
    intro l _
    constructor
    · intro w v f e
      obtain rfl := List.eq_nil_of_length_eq_zero f.2
      obtain rfl := List.eq_nil_of_length_eq_zero e.2
      exact ⟨fun _ _ _ _ => rfl,fun _ => rfl⟩
    · intro w h P _
      obtain rfl := List.eq_nil_of_length_eq_zero h.2
      exact Iff.rfl
    intro t w h
    have := h.2
    simp at this
  | succ k ih =>
    obtain ⟨I,G,g,p⟩ := ih (limit U C) (lift U C L)
    let J := picked U C k I
    refine ⟨J,fun l => G l ∧ Ready U (k+1) J C L l,⟨⟨g.1,?_⟩,?_⟩,fun _ e => e.2⟩
    · have q (w) (a : part (k+1) [] w) : False := by
        have d := a.1.length_le
        rw [a.2,List.length_nil] at d
        omega
      exact ⟨fun _ _ h => False.elim (q _ h),fun _ h => False.elim (q _ h),
        fun _ _ h => False.elim (q _ h)⟩
    intro l a
    apply u.up (u.meet (g.2 l a.1) (often u k C L l))
    exact fun _ e => ⟨⟨e.1.1,append u (p _ a.1) a.2 e.2⟩,e.1.2⟩

theorem longEnough {G} (u : Ultra U) (g : Tree U G) (n k) :
    ∃ l, G l ∧ List.Pairwise (· > ·) l ∧ long n k l := by
  obtain ⟨a,_,e,_⟩ := u.wide _ (g.2 [] g.1) 0
  have b (j : Nat) : ∃ l, G l ∧ List.Pairwise (· > ·) l ∧ a ∈ l ∧ j+1 = l.length := by
    induction j with
    | zero => exact ⟨[a],e,by simp,List.mem_cons_self,rfl⟩
    | succ j ih =>
      obtain ⟨l,h,p,q,s⟩ := ih
      obtain ⟨t,_,x,y⟩ := u.wide _ (g.2 l h) 0
      exact ⟨t::l,x,List.pairwise_cons.mpr ⟨y,p⟩,List.mem_cons_of_mem _ q,congrArg Nat.succ s⟩
  obtain ⟨l,h,p,q,s⟩ := b (n+a+k)
  exact ⟨l,h,p,a,q,Nat.le_of_eq s⟩

theorem transfer (u : Ultra U) (w : Word) (C : Nat → Ramsey.Paint) :
    U (fun t => ∀ x ∈ subs w, ∀ y ∈ subs w,
      (C t x = C t y ↔ sig U (fun i => C i x) = sig U (fun i => C i y))) := by
  apply allOf u (subs w)
  intro x _
  apply allOf u (subs w)
  intro y _
  rw [signature u]
  exact correct u (fun t => C t x = C t y)

theorem exactRun (n k : Nat) : Peak (avoids n k) (endPoint n k) := by
  obtain ⟨U,u,_⟩ := Blocks.idempotent
  have stop : ¬∀ t, ∃ N ≥ t, avoids n k N := by
    intro g
    let C : Nat → Ramsey.Paint := fun j => choose (choose_spec (g j)).2
    obtain ⟨I,G,p,z⟩ := erdosRado u k (fun x => sig U (fun j => C j x)) []
    obtain ⟨l,a,h,b⟩ := longEnough u p n k
    have cover := allOf u l (fun x i => x < i) (fun x _ => u.tail (x+1))
    obtain ⟨t,_,v,q⟩ := u.wide _ (u.meet cover (transfer u l C)) 0
    apply choose_spec (choose_spec (g t)).2
    refine ⟨l,h,fun x e => Nat.lt_of_lt_of_le (v x e) (choose_spec (g t)).1,b,I,?_⟩
    intro x y r s
    exact (q x (listed r.1) y (listed s.1)).trans ((z _ a).colors x y r s)
  obtain ⟨b,e⟩ := Classical.not_forall.mp stop
  apply hasPeak (b:=b)
  · exact fun v h => Nat.le_of_not_ge (fun p => e ⟨_,p,h⟩)
  exact ⟨0,fun _ => 0,fun ⟨_,_,h,⟨a,e,_⟩,_⟩ => Nat.not_lt_zero _ (h a e)⟩

end Positions

end
end TreeColors
