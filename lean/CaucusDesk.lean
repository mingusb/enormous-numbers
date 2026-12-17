import CaucusLens

/-! The old grid can be placed on any four different roles. -/
namespace Caucus
open Classical
noncomputable section

open Tickets (Axis Address Lamp Cell Display doubles starts panel)

def Layout (e : Axis → Role) := ∀ i j, e i = e j → i = j
def shrink (e : Axis → Role) (s : Profile) : Cell := fun i => unfoldPath (s (e i))

def represented (n : Nat) (f : Lamp) :=
  ∀ e, Layout e → ballot n (fun s => f (shrink e s))

theorem nativeField {k : Nat} {f : Field} (h : f ∈ fields) : f ∈ dictionary k := by
  cases k with
  | zero => exact h
  | succ => rw [dictionary.eq_2];exact List.mem_append_left _ h

theorem growIndex {n} {f g : Display} (u : transcribe f ∈ dictionary n)
    (w : transcribe g ∈ dictionary n) :
    transcribe (fun t => Tickets.paste (f t) (g t)) ∈ dictionary (n+1) := by
  rw [dictionary.eq_2]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,u,List.mem_map.mpr ⟨_,w,funext fun _ => (joined _ _).symm⟩⟩)

theorem docket {f} (h : Tickets.enters f) :
    transcribe f ∈ dictionary roles.length := by
  have single (p : Display) (u : p ∈ doubles Tickets.cards) : transcribe p ∈ dictionary 4 := by
    rcases List.mem_append.mp u with a|a
    · exact nativeField (inventory _ a)
    obtain ⟨b,x,d⟩ := List.mem_flatMap.mp a
    obtain ⟨c,y,rfl⟩ := List.mem_map.mp d
    exact growIndex (n:=3) (nativeField (inventory _ x)) (nativeField (inventory _ y))
  rcases List.mem_append.mp h with g|g
  · rcases List.mem_append.mp g with a|a
    · exact nativeField (inventory _ a)
    obtain ⟨b,x,d⟩ := List.mem_flatMap.mp a
    obtain ⟨c,y,rfl⟩ := List.mem_map.mp d
    exact growIndex (n:=4) (nativeField (inventory _ x)) (nativeField (inventory _ y))
  obtain ⟨b,x,d⟩ := List.mem_flatMap.mp g
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp d
  exact growIndex (single _ x) (single _ y)

theorem request (j : Role) {f} (h : Tickets.enters f) : (j,transcribe f) ∈ requests :=
  List.mem_flatMap.mpr ⟨j,allRoles _,List.mem_map.mpr ⟨_,docket h,rfl⟩⟩

theorem original {f} (h : f ∈ Tickets.origins) : represented 0 f := by
  obtain ⟨a,c,p⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp p
  obtain ⟨j,_,p⟩ := List.mem_flatMap.mp p
  obtain ⟨b,d,rfl⟩ := List.mem_map.mp p
  intro e _
  rw [ballot]
  refine ⟨[(e i,transcribe a),(e j,transcribe b)],?_,?_⟩
  · intro t u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl
    · exact request _ c
    exact request _ d
  funext s
  apply propext
  simp only [filed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    transcribe,starts,shrink]
  constructor
  · rintro ⟨x,p,q⟩
    exact ⟨complete x,by rw [realization,← p,inverse],by rw [realization,← q,inverse]⟩
  rintro ⟨x,p,q⟩
  exact ⟨project x,by rw [p,restore],by rw [q,restore]⟩

end
end Caucus
