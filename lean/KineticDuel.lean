import KineticStair

namespace Kinetic
open Classical TreeColors
noncomputable section

abbrev SceneC := Nat → Crown
def drawn (s : Scene) : SceneC := fun i => wrap (s i)
def enter (a : Crown) (s : SceneC) : SceneC :=
  fun i => if i = 0 then a else s (i-1)

theorem afterMove (a : Tree) (s : Scene) : enter (wrap a) (drawn s) = drawn (TreeColors.add a s) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [enter,drawn,TreeColors.add]

def agree (k : Nat) (s t : SceneC) :=
  ∀ i, i < k → ∀ j, j < k →
    (s i = s j ↔ t i = t j) ∧ (childOf (s i) (s j) ↔ childOf (t i) (t j))

theorem agreeIff (k) (s t : Scene) :
    agree k (drawn s) (drawn t) ↔ board k s = board k t := by
  unfold agree drawn board
  simp only [wrapped,wrappedEdge]
  constructor
  · intro h
    funext i j
    have q := h i.val i.isLt j.val j.isLt
    exact Prod.ext (propext q.1) (propext q.2)
  intro h i p j q
  have v := congrFun (congrFun h ⟨i,p⟩) ⟨j,q⟩
  exact ⟨Iff.of_eq (congrArg Prod.fst v),Iff.of_eq (congrArg Prod.snd v)⟩

abbrev Position := Nat → SceneC → SceneC → Prop

def roundC (u : Position) (k : Nat) (s t : SceneC) :=
  agree k s t ∧
  (∀ x, ∃ y, u (k+1) (enter x s) (enter y t)) ∧
  (∀ y, ∃ x, u (k+1) (enter x s) (enter y t))

def duel : Nat → Position := count agree (fun _ => roundC)

theorem duelOK (d k) (s t : Scene) :
    duel d k (drawn s) (drawn t) ↔ color d k s = color d k t := by
  induction d generalizing s t k with
  | zero => exact agreeIff k s t
  | succ d ih =>
    change roundC (duel d) k (drawn s) (drawn t) ↔ _
    constructor
    · rintro ⟨p,h,a⟩
      refine Prod.ext ((agreeIff _ _ _).mp p) ?_
      funext c
      apply propext
      change (∃ x, color d (k+1) (TreeColors.add x s) = c) ↔
        (∃ y, color d (k+1) (TreeColors.add y t) = c)
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨y,w⟩ := h (wrap x)
        obtain ⟨b,rfl⟩ := wrapEvery y
        rw [afterMove,afterMove] at w
        exact ⟨b,((ih _ _ _).mp w).symm⟩
      rintro ⟨y,rfl⟩
      obtain ⟨x,w⟩ := a (wrap y)
      obtain ⟨b,rfl⟩ := wrapEvery x
      rw [afterMove,afterMove] at w
      exact ⟨b,(ih _ _ _).mp w⟩
    intro h
    refine ⟨(agreeIff _ _ _).mpr (sameBoard h),?_,?_⟩
    · intro x
      obtain ⟨b,rfl⟩ := wrapEvery x
      obtain ⟨c,w⟩ := reply h b
      exact ⟨wrap c,by rw [afterMove,afterMove];exact (ih _ _ _).mpr w.symm⟩
    intro y
    obtain ⟨b,rfl⟩ := wrapEvery y
    obtain ⟨c,w⟩ := reply h.symm b
    exact ⟨wrap c,by rw [afterMove,afterMove];exact (ih _ _ _).mpr w⟩

def tie (d m n : Nat) := duel d 1 (fun _ => bed m) (fun _ => bed n)

theorem tieOK (d m n) : tie d m n ↔ shade d m = shade d n :=
  duelOK d 1 (fun _ => stair m) (fun _ => stair n)

end
end Kinetic
