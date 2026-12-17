import ColorUltra

/-! A free idempotent ultrafilter for positive sums, in zero-based coordinates.
Finite intersections implement compactness of the right translations. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal

def plus (i j : Nat) := i + j + 1
def lift (V : Collection) (p : SetN) : SetN := fun i => V (fun j => p (plus i j))
def mul (U V : Collection) : Collection := fun p => U (lift V p)

variable {U V W F : Collection}

theorem prod (u : Ultra U) (v : Ultra V) : Ultra (mul U V) := by
  constructor
  · intro p b n
    obtain ⟨i,h,c⟩ := u.wide _ b n
    obtain ⟨j,_,a⟩ := v.wide _ c 0
    exact ⟨plus i j,by unfold plus; omega,a⟩
  · intro p q b e
    exact u.up b (fun _ a => v.up a (fun _ t => e t))
  · intro p q b e
    exact u.up (u.meet b e) (fun _ a => v.meet a.1 a.2)
  intro p
  rcases u.either (lift V p) with a|a
  · exact .inl a
  exact .inr (u.up a (fun _ b => v.compl b))

theorem assoc (U V W : Collection) : mul (mul U V) W = mul U (mul V W) := by
  funext p
  unfold mul lift
  apply congrArg U
  funext i
  apply congrArg V
  funext j
  apply congrArg W
  funext k
  exact congrArg p (show plus (plus i j) k = plus i (plus j k) by unfold plus; omega)

def Holds (F U : Collection) := Ultra U ∧ Sub F U
def Stable (F : Collection) :=
  (∃ U, Holds F U) ∧ ∀ U V, Holds F U → Holds F V → Sub F (mul U V)

theorem close {C : Family Collection} (c : Chain C) (h : ∀ F, C F → Stable F) :
    Stable (union C) := by
  constructor
  · apply extend
    intro l e k
    by_cases b : ∃ F, C F
    · obtain ⟨F,m,t⟩ := gather c b l e
      obtain ⟨U,u,r⟩ := (h _ m).1
      exact u.joint l (fun p b => r (t p b)) k
    refine ⟨k,Nat.le_refl _,?_⟩
    intro p q
    obtain ⟨F,u,_⟩ := e p q
    exact False.elim (b ⟨F,u⟩)
  intro U V a b p w
  obtain ⟨F,m,t⟩ := w
  exact (h _ m).2 _ _ ⟨a.1,trans (into m) a.2⟩ ⟨b.1,trans (into m) b.2⟩ t

def push (F V : Collection) : Collection := fun p => ∀ U, Holds F U → mul U V p
def pull (F V W : Collection) : Collection :=
  fun p => F p ∨ ∃ q, W q ∧ p = lift V q

theorem bundle (v : Ultra V) (w : Ultra W) {l} (h : From (pull F V W) l) :
    ∃ q, W q ∧ ∀ U, Holds F U → mul U V q → U (Hit l) := by
  induction l with
  | nil => exact ⟨fun _ => True,w.all (fun _ => trivial),fun _ u _ => u.1.all (by simp [Hit])⟩
  | cons p l ih =>
    obtain ⟨q,a,b⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have one : ∃ s, W s ∧ ∀ U, Holds F U → mul U V s → U p := by
      rcases h p List.mem_cons_self with t|⟨s,u,e⟩
      · exact ⟨fun _ => True,w.all (fun _ => trivial),fun _ r _ => r.2 t⟩
      rw [e]
      exact ⟨s,u,fun _ _ t => t⟩
    obtain ⟨s,m,r⟩ := one
    refine ⟨both s q,w.meet m a,?_⟩
    intro U u t
    have y := prod u.1 v
    have d := r _ u (y.up t (fun _ x => x.1))
    have e := b _ u (y.up t (fun _ x => x.2))
    apply u.1.up (u.1.meet d e)
    intro i j x z
    rcases List.mem_cons.mp z with rfl|g
    · exact j.1
    exact j.2 x g

theorem image (v : Ultra V) (w : Ultra W) (a : Sub (push F V) W) :
    ∃ U, Holds F U ∧ mul U V = W := by
  have h : Joint (pull F V W) := by
    intro l e n
    obtain ⟨p,b,r⟩ := bundle v w e
    have f : ∃ U, Holds F U ∧ mul U V p := by
      apply Classical.byContradiction
      intro d
      apply w.clean b
      apply a
      intro U u
      exact (prod u.1 v).compl (fun t => d ⟨U,u,t⟩)
    obtain ⟨U,u,t⟩ := f
    exact u.1.wide _ (r U u t) n
  obtain ⟨U,u,s⟩ := extend h
  exact ⟨U,⟨u,fun _ z => s (.inl z)⟩,
    (w.eq (prod u v) (fun p z => s (.inr ⟨p,z,rfl⟩))).symm⟩

theorem idempotent : ∃ U, Ultra U ∧ mul U U = U := by
  obtain ⟨F,b,mx⟩ := maximal Stable (fun _ => close)
  obtain ⟨V,v⟩ := b.1
  have a : Sub F (push F V) := fun _ t U u => b.2 U V u v t
  have ps : Stable (push F V) := by
    constructor
    · exact ⟨mul V V,prod v.1 v.1,fun _ h => h V v⟩
    intro W X w x p e
    obtain ⟨U,u,rfl⟩ := image v.1 x.1 x.2
    rw [← assoc]
    exact e _ ⟨prod w.1 u.1,b.2 W U ⟨w.1,trans a w.2⟩ u⟩
  obtain ⟨M,m,e⟩ := image v.1 v.1 (trans (mx _ ps a) v.2)
  have key (U) (u : Ultra U) :
      Sub (pull F V V) U ↔ Sub F U ∧ mul U V = V := by
    constructor
    · intro c
      exact ⟨fun _ t => c (.inl t),
        (v.1.eq (prod u v.1) (fun p z => c (.inr ⟨p,z,rfl⟩))).symm⟩
    intro c p z
    rcases z with t|⟨q,y,rfl⟩
    · exact c.1 t
    show mul U V q
    rwa [c.2]
  have ks : Stable (pull F V V) := by
    constructor
    · exact ⟨M,m.1,(key _ m.1).mpr ⟨m.2,e⟩⟩
    intro W X w x
    obtain ⟨g,d⟩ := (key _ w.1).mp w.2
    obtain ⟨j,k⟩ := (key _ x.1).mp x.2
    exact (key _ (prod w.1 x.1)).mpr
      ⟨b.2 _ _ ⟨w.1,g⟩ ⟨x.1,j⟩,by rw [assoc,k,d]⟩
  exact ⟨V,v.1,((key _ v.1).mp (trans (mx _ ks (fun _ t => .inl t)) v.2)).2⟩

end Blocks

end
end TreeColors
