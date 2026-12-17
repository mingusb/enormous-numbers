import ColorMatch

namespace TreeColors
noncomputable section
namespace MatchBox
open Sign

def Good (n : Nat) (x : Text) := ∀ a ∈ x, ink a ∈ alphabet n

theorem data (n a : Nat) : ink (some a) ∈ alphabet n ↔ a ≤ n := by
  simp [alphabet,Nat.lt_succ_iff]

theorem tagGood {n w} (s : ∀ a ∈ w, a ≤ n) : Good n (tag w) := by
  intro a h
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  exact (data n v).mpr (s _ m)

theorem shape {n x y} (a : Duet.small n x) (b : Duet.small n y) :
    Good n (state (x,y)) ∧ state (x,y) ≠ [] ∧ (state (x,y)).length ≤ 2*n+3 := by
  have u := a.1
  have v := b.1
  refine ⟨?_,by simp [state],by simp [state,tag]; omega⟩
  intro i m
  rcases List.mem_append.mp m with l|r
  · exact tagGood (n:=n) (w:=x.reverse) (fun _ t => a.2 _ (List.mem_reverse.mp t)) i l
  rcases List.mem_cons.mp r with rfl|r
  · simp [alphabet]
  exact tagGood b.2 _ r

theorem lengths (x : Text) :
    (right x).length = 2*x.length ∧ (left x).length = 2*x.length := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t ih =>
    change (ink a::tick::right t).length = _ ∧ (tick::ink a::left t).length = _
    simp only [List.length_cons,ih]; omega

theorem valid {n x} (h : Good n x) :
    (∀ a ∈ right x, a ∈ alphabet n) ∧ (∀ a ∈ left x, a ∈ alphabet n) := by
  have t : tick ∈ alphabet n := by simp [alphabet]
  constructor <;> intro a p <;> obtain ⟨i,m,l⟩ := List.mem_flatMap.mp p
  · simp at l
    rcases l with rfl|rfl
    · exact h i m
    exact t
  simp at l
  rcases l with rfl|rfl
  · exact t
  exact h i m

theorem space (n) : 4*n+10 ≤ (n+6)^2 := by
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

theorem smallState {n x y} (a : Duet.small n x) (b : Duet.small n y) :
    Small n (right (state (x,y))) ∧ Small n (left (state (x,y))) := by
  obtain ⟨u,v,w⟩ := shape a b
  have l := List.length_pos_iff.mpr v
  obtain ⟨h,k⟩ := lengths (state (x,y))
  have e := space n
  exact ⟨⟨List.length_pos_iff.mp (by omega),by omega,(valid u).1⟩,
    ⟨List.length_pos_iff.mp (by omega),by omega,(valid u).2⟩⟩

theorem budget {n G} (b : Duet.Small n G) : Budget n (code n G) := by
  obtain ⟨a,c,d,h⟩ := b
  have e := space n
  refine ⟨by simp [code]; omega,?_⟩
  intro q m
  simp only [code,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range] at m
  rcases m with (rfl|rfl|rfl)|⟨x,l,rfl⟩|⟨p,t,rfl⟩
  · obtain ⟨u,_,w⟩ := shape a c
    change (state G.1).length ≤ 2*n+3 at w
    have i := (lengths (state G.1)).1
    have r := (valid u).1
    refine ⟨⟨by simp [startAt],by simp [startAt]; omega,?_⟩,
      ⟨by simp [startAt],by simp [startAt]; omega,by simp [startAt,alphabet]⟩⟩
    intro z m
    simp only [startAt,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|m|rfl|rfl
    · simp [alphabet]
    · simp [alphabet]
    · exact r _ m
    · simp [alphabet]
    · simp [alphabet]
  · simp [Small,ending,alphabet]; omega
  · simp [Small,border,alphabet]; omega
  · have v := (data n x).mpr (by omega)
    simp [copy,tile,Small,left,right,show tick ∈ alphabet n by simp [alphabet],v]
    omega
  obtain ⟨r,s,t,u⟩ := h p t
  exact ⟨(smallState s u).1,(smallState r t).2⟩

end MatchBox

end
end TreeColors
