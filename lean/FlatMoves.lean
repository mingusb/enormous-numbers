import FlatLevels

namespace FlatTables
open Classical Census Harmonics
noncomputable section

def loseOne : Row → Row
  | [] => []
  | x :: l => x :: l.tail

def flip : Row → Row
  | [] => []
  | [x] => [x]
  | x :: y :: r => y :: x :: r

def cycle : Row → Row
  | [] => []
  | [x] => [x]
  | [x,y] => [x,y]
  | x :: y :: z :: r => y :: z :: x :: r

def vary (p : Field) : Field := fun M z l => ∃ x, admissible M x ∧ p M z (x::l)
def remove (p : Field) : Field := fun M z l => p M z l.tail
def bypass (p : Field) : Field := fun M z l => p M z (loseOne l)
def reverseTwo (p : Field) : Field := fun M z l => p M z (flip l)
def turn (p : Field) : Field := fun M z l => p M z (cycle l)

theorem varies (p) : pull (vary p) = extra (pull p) := by
  funext M z l
  apply propext
  constructor
  · rintro ⟨x,a,h⟩
    obtain ⟨x,rfl⟩ := allowed.mp a
    exact ⟨x,h⟩
  rintro ⟨x,h⟩
  exact ⟨_,allowed.mpr ⟨x,rfl⟩,h⟩

theorem removes (p) : pull (remove p) = drop (pull p) := by
  funext M z l
  cases l <;> rfl

theorem bypasses (p) : pull (bypass p) = skip (pull p) := by
  funext M z l
  cases l with
  | nil => rfl
  | cons _ l => cases l <;> rfl

theorem reversed (p) : pull (reverseTwo p) = exchange (pull p) := by
  funext M z l
  cases l with
  | nil => rfl
  | cons _ l => cases l <;> rfl

theorem turns (p) : pull (turn p) = rotate (pull p) := by
  funext M z l
  cases l with
  | nil => rfl
  | cons _ l => cases l with
    | nil => rfl
    | cons _ l => cases l <;> rfl

def changes := [vary,remove,bypass,reverseTwo,turn]

theorem changeList (p) :
    (changes.map fun f => pull (f p)) = (operations.map fun f => f (pull p)) := by
  simp only [changes,operations,List.map_cons,List.map_nil,varies,removes,bypasses,reversed,turns]

def update (n : Nat) (s : Palette) (p : Field) :=
  typing (stages n) p ∨ s p ∨ (∃ f ∈ changes, ∃ r, s r ∧ p = f r)

theorem updateRead (n s) :
    through (update n s) = generatorsAt n (through s) := by
  funext p
  apply propext
  unfold generatorsAt
  rw [← typed,allTags]
  constructor
  · rintro ⟨q,h,rfl⟩
    rcases h with h|h|⟨f,u,r,v,rfl⟩
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr (.inl ⟨_,h,rfl⟩)
    have b : pull (f r) ∈ operations.map (fun g => g (pull r)) := by
      rw [← changeList]
      exact List.mem_map_of_mem u
    obtain ⟨g,t,e⟩ := List.mem_map.mp b
    exact .inr (.inr ⟨_,t,_,⟨r,v,rfl⟩,e.symm⟩)
  rintro (⟨q,h,rfl⟩ | ⟨q,h,rfl⟩ | ⟨g,t,_,⟨r,v,rfl⟩,rfl⟩)
  · exact ⟨_,.inl h,rfl⟩
  · exact ⟨_,.inr (.inl h),rfl⟩
  have b : g (pull r) ∈ changes.map (fun f => pull (f r)) := by
    rw [changeList]
    exact List.mem_map_of_mem t
  obtain ⟨f,u,e⟩ := List.mem_map.mp b
  exact ⟨_,.inr (.inr ⟨_,u,r,v,rfl⟩),e⟩

end
end FlatTables
