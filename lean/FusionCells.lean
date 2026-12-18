import FusionActions

namespace Fusion.Bridge
open Classical Canopy
noncomputable section
def row (s : Frame) (i : Nat) : Wires := ⟨fun d => s d i⟩

instance (priority := high) : Vessel Frame :=
  vesselOf row (fun f d i => (f i).val d) (fun _ => rfl) (fun _ => rfl)

theorem frames : Domain Frame 12 := (Domain.num.fn columnLane).new rfl

theorem rows : Source row 20 := by
  intro α β
  have a := Domain.num.fn columnLane
  have r := here (openLab α β) Frame
  have t := repack r (g:=fun i => row i.2) (fun _ => rfl)
  exact (frames.lam a t).weaken (n:=20) (by decide)

def populated (n : Nat) : Wires :=
  ⟨fun | 0 => (n : Nat) | j+1 => blank (j+1)⟩

theorem zeros (q : Wires) : (q.val 0 = (0 : Nat) ∧ ∀ d x, acts useLane d q x q)
    ↔ q = populated 0 := by
  constructor
  · rintro ⟨h,a⟩
    apply columnEq.mpr
    intro i
    rw [show (populated 0).val i = blank i from by cases i <;> rfl]
    induction i with
    | zero => exact h
    | succ d ih =>
      funext x
      obtain ⟨t,rfl⟩ := anyCell q d x
      exact (a d t).trans ih
  rintro rfl
  refine ⟨rfl,fun d x => ?_⟩
  change blank d = _
  cases d <;> rfl

theorem firstOnly (n : Nat) (a : Wires) :
    (a.val 0 = n ∧ ∀ d, agree (d+1) a (populated 0)) ↔ a = populated n := by
  constructor
  · rintro ⟨h,q⟩
    exact columnEq.mpr fun | 0 => h | d+1 => q d
  rintro rfl
  exact ⟨rfl,fun _ => rfl⟩

def implant (s : Frame) (d i : Nat) (x : Frame) : Frame := setPort s d i (x d 0)

theorem oneEdit (s : Frame) (d i : Nat) (x t : Frame) :
    (∀ k j, if d = k ∧ j = i then agree k (row t j) (row x 0)
      else agree k (row t j) (row s j)) ↔ t = implant s d i x := by
  have check (k j) : implant s d i x k j =
      if d = k ∧ j = i then x k 0 else s k j := by
    unfold implant setPort
    by_cases h : d = k
    · subst k
      simp
    simp [h]
  rw [funext_iff]
  apply forall_congr'
  intro k
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [check]
  by_cases h : d = k ∧ j = i
  · simp only [ite_eq_left h];rfl
  simp only [ite_eq_right h];rfl

end
end Fusion.Bridge
