import ClockFields

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

theorem inject.{i,j} {A : Sort j} {a b : A} (h : light.{i,j} a = light.{i,j} b) :
    a = b := by cases h; rfl

theorem seen.{i,j} {A : Sort j} (a : A) (k : A → Field.{max i j}) :
    detect.{i,j} A (light.{i,j} a) k = k a := by
  have h : ∃ b : A, light.{i,j} b = light.{i,j} a := ⟨a,rfl⟩
  rw [detect, dite_eq_left h]
  exact congrArg k (inject (choose_spec h))

theorem wide.{i,j,k} {x y : Signal.{max i (j+1) (k+1) ((imax j k)+1)}}
    {s : List Field.{max i (j+1) (k+1) ((imax j k)+1)}}
    {X : Sort j} {Y : X → Sort k}
    (hx : x s = light.{max i (j+1) (k+1) ((imax j k)+1),_} X)
    (hy : ∀ a, y (light.{max i (j+1) (k+1) ((imax j k)+1),_} a :: s) =
      light.{max i (j+1) (k+1) ((imax j k)+1),_} (Y a))
    (on : (A : Sort j) → (A → Sort k) → Field.{max i (j+1) (k+1) ((imax j k)+1)}) :
    window.{i,j,k} x y s on = on X Y := by
  rw [window, hx, seen]
  have h : ∃ B : X → Sort k, ∀ a, light.{max i (j+1) (k+1) ((imax j k)+1),_} (B a) =
      y (light.{max i (j+1) (k+1) ((imax j k)+1),_} a :: s) := ⟨Y, fun a => (hy a).symm⟩
  rw [fieldOf, dite_eq_left h]
  exact congrArg (on X) (funext fun a => inject ((choose_spec h a).trans (hy a)))

end
end ReturnLaw.Clock
