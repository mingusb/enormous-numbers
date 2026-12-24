import SetSyntax
import Mathlib.Order.WellFoundedSet

/-! Decomposition into branches below the least vertex. The labels use the
two color predicates in the cited formula. An embedding preserves all binary
meets, with no order imposed on siblings and no requirement on the root. -/
namespace TreeExistence
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

abbrev Z := SetCoding.Z
abbrev Color := Bool × Bool

structure T where
  v : Finset Z
  rt : Z
  col : Z → Color
  rel : Z → Z → Prop
  member : rt ∈ v
  least : ∀ x ∈ v, rel rt x
  refl : ∀ x ∈ v, rel x x
  anti : ∀ x ∈ v, ∀ y ∈ v, rel x y → rel y x → x = y
  trans : ∀ x ∈ v, ∀ y ∈ v, ∀ z ∈ v, rel x y → rel y z → rel x z
  chain : ∀ x ∈ v, ∀ y ∈ v, ∀ z ∈ v, rel x z → rel y z → rel x y ∨ rel y x

def T.meet (t : T) (x y z : Z) : Prop :=
  (t.rel z x ∧ t.rel z y) ∧ ∀ w ∈ t.v, t.rel w x → t.rel w y → t.rel w z

def Maps (t s : T) (f : Z → Z) :=
  (∀ x ∈ t.v, f x ∈ s.v) ∧
  (∀ x ∈ t.v, s.col (f x) = t.col x) ∧
  (∀ x ∈ t.v, ∀ y ∈ t.v, f x = f y → x = y) ∧
  ∀ x ∈ t.v, ∀ y ∈ t.v, ∀ z ∈ t.v, t.meet x y z → s.meet (f x) (f y) (f z)
def Emb (t s : T) := ∃ f, Maps t s f

theorem same (t : T) : Emb t t :=
  ⟨id,fun _ h => h,fun _ _ => rfl,fun _ _ _ _ h => h,fun _ _ _ _ _ _ h => h⟩
theorem chain {t s u : T} (f : Emb t s) (g : Emb s u) : Emb t u := by
  obtain ⟨f,a,b,c,d⟩ := f
  obtain ⟨g,e,r,p,q⟩ := g
  exact ⟨g ∘ f,fun x h => e _ (a _ h),fun x h => (r _ (a _ h)).trans (b _ h),
    fun x hx y hy h => c _ hx _ hy (p _ (a _ hx) _ (a _ hy) h),
    fun x hx y hy z hz h => q _ (a _ hx) _ (a _ hy) _ (a _ hz) (d _ hx _ hy _ hz h)⟩
instance : IsPreorder T Emb where
  refl := same
  trans := fun _ _ _ => chain

namespace T
variable {t : T} {x y z w u : Z}
def above (t : T) (x : Z) := t.v.filter (t.rel x)
theorem inAbove : y ∈ t.above x ↔ y ∈ t.v ∧ t.rel x y := Finset.mem_filter
def sub (t : T) (x : Z) (h : x ∈ t.v) : T where
  v := t.above x
  rt := x
  col := t.col
  rel := t.rel
  member := inAbove.mpr ⟨h,t.refl x h⟩
  least := fun _ e => (inAbove.mp e).2
  refl := fun _ e => t.refl _ (inAbove.mp e).1
  anti := fun _ a _ b => t.anti _ (inAbove.mp a).1 _ (inAbove.mp b).1
  trans := fun _ a _ b _ c => t.trans _ (inAbove.mp a).1 _ (inAbove.mp b).1 _ (inAbove.mp c).1
  chain := fun _ a _ b _ c => t.chain _ (inAbove.mp a).1 _ (inAbove.mp b).1 _ (inAbove.mp c).1
theorem inSub {h : x ∈ t.v} : y ∈ (t.sub x h).v ↔ y ∈ t.v ∧ t.rel x y := inAbove

theorem meetSub {hu : u ∈ t.v} (hx : x ∈ (t.sub u hu).v) (hz : z ∈ (t.sub u hu).v) :
    (t.sub u hu).meet x y z ↔ t.meet x y z := by
  constructor
  · rintro ⟨a,m⟩
    obtain ⟨xv,ux⟩ := inSub.mp hx
    obtain ⟨zv,uz⟩ := inSub.mp hz
    refine ⟨a,?_⟩
    intro w hw wx wy
    rcases t.chain u hu w hw x xv ux wx with left|right
    · exact m w (inSub.mpr ⟨hw,left⟩) wx wy
    · exact t.trans w hw u hu z zv right uz
  · rintro ⟨a,m⟩
    exact ⟨a,fun w hw => m w (inSub.mp hw).1⟩

theorem embedsSub (h : x ∈ t.v) : Emb (t.sub x h) t :=
  ⟨id,fun _ e => (inSub.mp e).1,fun _ _ => rfl,fun _ _ _ _ e => e,
    fun _ a _ _ _ c m => (meetSub a c).mp m⟩
def Child (t : T) (x : Z) :=
  x ∈ t.v ∧ x ≠ t.rt ∧ ∀ w ∈ t.v, t.rel w x → w ≠ t.rt → w = x
theorem notRoot (hx : x ∈ t.v) (ne : x ≠ t.rt) : ¬t.rel x t.rt :=
  fun h => ne (t.anti x hx _ t.member h (t.least _ hx))
theorem subSmaller (c : t.Child x) : (t.sub x c.1).v.card < t.v.card := by
  apply Finset.card_lt_card
  exact ⟨fun _ h => (inSub.mp h).1,fun h => notRoot c.1 c.2.1 (inSub.mp (h t.member)).2⟩

def down (t : T) (x : Z) := t.v.filter fun y => t.rel y x
theorem first (hx : x ∈ t.v) (ne : x ≠ t.rt) : ∃ u, t.Child u ∧ t.rel u x := by
  let s := t.v.filter fun a => a ≠ t.rt ∧ t.rel a x
  have sn : s.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,ne,t.refl _ hx⟩⟩
  obtain ⟨u,hu,least⟩ := Finset.exists_min_image s (fun a => (t.down a).card) sn
  obtain ⟨uv,un,ux⟩ := Finset.mem_filter.mp hu
  refine ⟨u,⟨uv,un,?_⟩,ux⟩
  intro w wv wu wn
  have le := least w (Finset.mem_filter.mpr ⟨wv,wn,t.trans w wv u uv x hx wu ux⟩)
  by_contra h
  have strict : t.down w ⊂ t.down u := by
    constructor
    · intro v hv
      obtain ⟨v1,v2⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨v1,t.trans v v1 w wv u uv v2 wu⟩
    · intro sub
      have a : u ∈ t.down u := Finset.mem_filter.mpr ⟨uv,t.refl u uv⟩
      exact h (t.anti _ wv _ uv wu (Finset.mem_filter.mp (sub a)).2)
  exact (Nat.not_lt_of_le le) (Finset.card_lt_card strict)

theorem common (cx : t.Child x) (cy : t.Child y) (hz : z ∈ t.v)
    (xz : t.rel x z) (yz : t.rel y z) : x = y := by
  rcases t.chain x cx.1 y cy.1 z hz xz yz with a|a
  · exact cy.2.2 x cx.1 a cx.2.1
  · exact (cx.2.2 y cy.1 a cy.2.1).symm

theorem meetRoot (h : t.meet x y t.rt) :
    ¬∃ u, t.Child u ∧ t.rel u x ∧ t.rel u y := by
  rintro ⟨u,c,a,b⟩
  exact notRoot c.1 c.2.1 (h.2 _ c.1 a b)
theorem splitMeet (hx : x ∈ t.v) (hy : y ∈ t.v)
    (h : ¬∃ u, t.Child u ∧ t.rel u x ∧ t.rel u y) : t.meet x y t.rt := by
  refine ⟨⟨t.least x hx,t.least y hy⟩,?_⟩
  intro w hw wx wy
  by_cases e : w = t.rt
  · subst w; exact t.refl _ hw
  obtain ⟨u,c,uw⟩ := first hw e
  exact (h ⟨u,c,t.trans u c.1 w hw x hx uw wx,t.trans u c.1 w hw y hy uw wy⟩).elim
end T

end
end TreeExistence
