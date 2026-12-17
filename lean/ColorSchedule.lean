import ColorBalance

namespace TreeColors
noncomputable section
namespace Mix
open Vanish

def fleet (n : Nat) (S : List Matrix) := S.map (encode (radius n))

theorem mapBudget {n S} (b : Vanish.Budget n S) : Budget n (fleet n S) := by
  refine ⟨by simpa [fleet] using b.1,?_⟩
  intro K m
  obtain ⟨A,t,rfl⟩ := List.mem_map.mp m
  exact fair (b.2 _ t)

theorem unmap {A B : Type} (f : A → B) {l : List A} {x : List B}
    (h : ∀ y ∈ x, y ∈ l.map f) :
    ∃ u : List A, (∀ a ∈ u, a ∈ l) ∧ x = u.map f := by
  induction x with
  | nil => exact ⟨[],fun _ m => (by cases m),rfl⟩
  | cons a x ih =>
    obtain ⟨m,t⟩ := List.forall_mem_cons.mp h
    obtain ⟨b,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,e,rfl⟩ := ih t
    exact ⟨b::u,List.forall_mem_cons.mpr ⟨p,e⟩,rfl⟩

theorem schedule {n S k} : Mixed (fleet n S) k ↔ Mortal S k := by
  constructor
  · rintro ⟨ks,d,b,h⟩
    obtain ⟨ms,m,rfl⟩ := unmap _ b
    exact ⟨ms,by simpa using d,m,(exactMix _ _).mp h⟩
  rintro ⟨ms,d,b,h⟩
  refine ⟨ms.map (encode (radius n)),by simpa using d,?_,(exactMix _ _).mpr h⟩
  intro K p
  obtain ⟨A,t,rfl⟩ := List.mem_map.mp p
  exact List.mem_map.mpr ⟨_,b A t,rfl⟩

theorem transport {n S k} (h : Vanish.First n S k) : First n (fleet n S) k :=
  ⟨mapBudget h.1,schedule.mpr h.2.1,fun _ t => h.2.2 _ (schedule.mp t)⟩

theorem attained (n : Nat) : Peak (fun k => ∃ S, First n S k) (size n) := by
  obtain ⟨b,h⟩ := finite n
  obtain ⟨S,t⟩ := (Vanish.attained n).1
  exact hasPeak (b:=b) (fun _ ⟨_,e⟩ => h _ _ e) ⟨_,_,transport t⟩

theorem lower (n) : Vanish.size n ≤ size n := by
  obtain ⟨S,t⟩ := (Vanish.attained n).1
  exact (attained n).2 _ ⟨_,transport t⟩

end Mix

theorem twentyFourthLarge : 256 ≤ twentyFourthEntry :=
  Nat.le_trans twentyThirdLarge (Nat.le_of_lt twentyFourthWins)

namespace PlotScale
theorem twentyFifthJump : unit twentyFourthEntry < twentyFifthEntry :=
  Nat.lt_of_lt_of_le (Nat.lt_trans (Duet.Engine.lower
    (Nat.le_trans (by decide : 4 ≤ 256) twentyFourthLarge))
    (Nat.lt_trans MatchBox.reduction Vanish.reduction)) (Mix.lower _)
end PlotScale

theorem twentyFifthWins : twentyFourthEntry < twentyFifthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentyFourthLarge)) PlotScale.twentyFifthJump


end
end TreeColors
