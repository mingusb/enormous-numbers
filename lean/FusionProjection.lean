import FusionEdits

/-! Every possible value at a wire is the projection of some full frame.
Pulling a predecessor relation back along this projection preserves and
reflects accessibility. Both directions are needed below. -/

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
theorem projects (d : Nat) (x : Lane d) : ∃ t : Frame, t d 0 = x :=
  ⟨setPort (Canopy.initial 0 0 0) d 0 x,by simp [setPort]⟩

theorem projectAcc {A B : Type} (p : B → A) (e : ∀ x, ∃ y, p y = x)
    (r : A → A → Prop) (v : B) :
    Acc (fun y x => r (p y) (p x)) v ↔ Acc r (p v) := by
  constructor
  · intro h
    induction h with
    | intro v _ ih =>
      apply Acc.intro
      intro x u
      obtain ⟨t,rfl⟩ := e x
      exact ih t u
  suffices f : ∀ x, Acc r x → ∀ y, p y = x → Acc (fun y x => r (p y) (p x)) y from
    fun h => f _ h v rfl
  intro x h
  induction h with
  | intro x _ ih =>
    rintro y rfl
    exact Acc.intro _ fun t q => ih _ q _ rfl

def hidden (g : Frame → Prop) (d i : Nat) (s : Frame) :=
  ∃ x : Frame, g (implant s d i x)

theorem hiddenTest (g : Frame → Prop) (d i : Nat) (s : Frame) :
    hidden g d i s ↔ ∃ x, g (setPort s d i x) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,h⟩
  rintro ⟨x,h⟩
  obtain ⟨v,rfl⟩ := projects d x
  exact ⟨v,h⟩

def accessible (g : Frame → Prop) (d i j k : Nat) (s : Frame) :=
  ∃ v, agree d (row s k) (row v 0) ∧
    Acc (fun y x => g (implant (implant s d i x) d j y)) v

theorem accessibleTest (g : Frame → Prop) (d i j k : Nat) (s : Frame) :
    accessible g d i j k s ↔ Acc (fun y x => g (setPort (setPort s d i x) d j y)) (s d k) := by
  let r (y x : Lane d) := g (setPort (setPort s d i x) d j y)
  have e := projectAcc (fun x : Frame => x d 0) (projects d) r
  constructor
  · rintro ⟨v,a,h⟩
    change s d k = v d 0 at a
    rw [a]
    exact (e v).mp h
  intro h
  obtain ⟨v,a⟩ := projects d (s d k)
  exact ⟨v,a.symm,(e v).mpr (a.symm ▸ (show Acc r (s d k) from h))⟩

end
end Fusion.Bridge
