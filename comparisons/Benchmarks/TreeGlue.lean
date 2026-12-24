import TreeSplit
namespace TreeExistence
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace T
abbrev Branch (t : T) := {x // t.Child x}
def piece {t : T} (b : t.Branch) := t.sub b.val b.property.1

variable {t s : T} {x y z : Z} {b c : t.Branch}
theorem piece_inj (t : T) : Function.Injective (piece (t:=t)) :=
  fun _ _ h => Subtype.ext (congrArg T.rt h)
theorem proper (b : t.Branch) : t.rt ∉ (piece b).v :=
  fun h => notRoot b.property.1 b.property.2.1 (inSub.mp h).2
theorem disjoint (h : x ∈ (piece b).v) (k : x ∈ (piece c).v) : b = c :=
  Subtype.ext (common b.property c.property (inSub.mp h).1 (inSub.mp h).2 (inSub.mp k).2)
theorem classify (h : x ∈ t.v) : x = t.rt ∨ ∃ b : t.Branch, x ∈ (piece b).v := by
  by_cases e : x = t.rt
  · exact Or.inl e
  obtain ⟨u,c,ux⟩ := first h e
  exact Or.inr ⟨⟨u,c⟩,inSub.mpr ⟨h,ux⟩⟩

/-- Assemble embeddings of different branches without identifying any of them. -/
theorem glue (lab : s.col s.rt = t.col t.rt) (g : t.Branch → s.Branch)
    (inj : Function.Injective g) (he : ∀ b, Emb (piece b) (piece (g b))) : Emb t s := by
  choose F ok using he
  have fix (x : Z) : ∃ y : Z, (x = t.rt → y = s.rt) ∧
      ∀ b : t.Branch, x ∈ (piece b).v → y = F b x := by
    by_cases h : ∃ b : t.Branch, x ∈ (piece b).v
    · obtain ⟨b,hb⟩ := h
      refine ⟨F b x,fun e => (proper b (e ▸ hb)).elim,?_⟩
      intro c hc
      rw [disjoint hb hc]
    · exact ⟨s.rt,fun _ => rfl,fun b hb => (h ⟨b,hb⟩).elim⟩
  choose f r link using fix
  have root := r t.rt rfl
  have into {x : Z} {b : t.Branch} (hx : x ∈ (piece b).v) : f x ∈ (piece (g b)).v := by
    rw [link x b hx]
    exact (ok b).1 _ hx
  have back {x : Z} (hx : x ∈ t.v) {b : t.Branch}
      (u : f x ∈ (piece (g b)).v) : x ∈ (piece b).v := by
    rcases classify hx with e|⟨c,hc⟩
    · exact (proper (g b) (r x e ▸ u)).elim
    have := inj (disjoint u (into hc))
    exact this.symm ▸ hc
  have inside (x : Z) (hx : x ∈ t.v) : f x ∈ s.v := by
    rcases classify hx with e|⟨b,hb⟩
    · rw [r x e]; exact s.member
    exact (inSub.mp (into hb)).1
  have reflects {x : Z} (hx : x ∈ t.v) (h : f x = s.rt) : x = t.rt := by
    rcases classify hx with e|⟨b,hb⟩
    · exact e
    exact (proper (g b) (h ▸ into hb)).elim
  refine ⟨f,inside,?_,?_,?_⟩
  · intro x hx
    rcases classify hx with e|⟨b,hb⟩
    · rw [e,root,lab]
    rw [link x b hb]
    exact (ok b).2.1 x hb
  · intro x hx y hy e
    rcases classify hx with h|⟨b,hb⟩
    · exact h.trans (reflects hy (e.symm.trans (r x h))).symm
    have k := back hy (b:=b) (e ▸ into hb)
    rw [link x b hb,link y b k] at e
    exact (ok b).2.2.1 _ hb _ k e
  · intro x hx y hy z hz hm
    rcases classify hz with e|⟨b,hb⟩
    · subst z
      rw [root]
      apply splitMeet (inside x hx) (inside y hy)
      rintro ⟨u,cu,ux,uy⟩
      let d : s.Branch := ⟨u,cu⟩
      have dx : f x ∈ (piece d).v := inSub.mpr ⟨inside x hx,ux⟩
      have dy : f y ∈ (piece d).v := inSub.mpr ⟨inside y hy,uy⟩
      rcases classify hx with h|⟨b,hb⟩
      · exact proper d (r x h ▸ dx)
      have key := disjoint dx (into hb)
      have k := back hy (b:=b) (key ▸ dy)
      exact meetRoot hm ⟨b.val,b.property,(inSub.mp hb).2,(inSub.mp k).2⟩
    have bz := (inSub.mp hb).2
    have bx : x ∈ (piece b).v := inSub.mpr ⟨hx,t.trans _ b.property.1 _ hz _ hx bz hm.1.1⟩
    have by' : y ∈ (piece b).v := inSub.mpr ⟨hy,t.trans _ b.property.1 _ hz _ hy bz hm.1.2⟩
    apply (meetSub (into bx) (into hb)).mp
    rw [link x b bx,link y b by',link z b hb]
    exact (ok b).2.2.2 _ bx _ by' _ hb ((meetSub bx hb).mpr hm)
end T

end
end TreeExistence
