import ParityLinks

namespace Parity
open Classical
noncomputable section

open Caucus (Role Field Profile Vote)

abbrev Chart := Role → Port
def faithful (e : Chart) := ∀ i j, e i = e j → i = j
def pull (e : Chart) (s : Point) : Profile := fun i => realize (s.1 (e i))
def readsVote (n : Nat) (p : Vote) := ∀ e, faithful e → pool n (fun s => p (pull e s))

theorem file {l : List (Role × Field)} (h : ∀ x ∈ l, x ∈ Caucus.requests) :
    readsVote 6 (Caucus.filed l) := by
  intro e _
  let g : Role × Field → Tensor := fun a s => pull e s a.1 = a.2 (decode s.2)
  have t : ∀ a ∈ l, pool 5 (g a) := by
    intro a b
    obtain ⟨i,_,w⟩ := List.mem_flatMap.mp (h _ b)
    obtain ⟨f,d,rfl⟩ := List.mem_map.mp w
    exact index d (e i)
  apply ((allAt l g t).image [] true).same
  intro s
  constructor
  · rintro ⟨z,⟨q,_⟩,u⟩
    have k : s.1 = z.1 := funext fun _ => q _ (by simp)
    exact ⟨decode z.2,fun a m => by unfold pull;rw [k];exact u _ m⟩
  rintro ⟨u,a⟩
  refine ⟨(s.1,feed u),⟨fun _ _ => rfl,by simp⟩,?_⟩
  intro j w
  simp only [g,reproduce]
  exact a _ w

def replace (e : Chart) (p : Profile) (s : Point) : Point :=
  (fun i => if h : ∃ j, e j = i then repr (p (choose h)) else s.1 i,s.2)

theorem matchProfile {e} (k : faithful e) (p : Profile) (s : Point) :
    pull e (replace e p s) = p := by
  funext j
  have a : ∃ l, e l = e j := ⟨j,rfl⟩
  simp only [pull,replace,dite_eq_left a,realized,k (choose a) j (choose_spec a)]

theorem matchOpen (e : Chart) {u p s} (a : Caucus.district u (pull e s) p) :
    parallel (u.map e) false s (replace e p s) := by
  refine ⟨?_,fun _ => rfl⟩
  intro i b
  unfold replace
  dsimp
  split
  · rename_i h
    have d : choose h ∉ u := fun y => b (List.mem_map.mpr ⟨_,y,choose_spec h⟩)
    rw [← a _ d,pull,choose_spec h,reflected]
  rfl

theorem matchBack {e} (k : faithful e) {u : List Role} {s t} (a : parallel (u.map e) false s t) :
    Caucus.district u (pull e s) (pull e t) := by
  intro j b
  have h : e j ∉ u.map e := by
    intro c
    obtain ⟨i,p,d⟩ := List.mem_map.mp c
    exact b (k _ _ d ▸ p)
  exact congrArg realize (a.1 _ h)

end
end Parity
