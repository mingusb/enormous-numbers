import CaucusFinite

namespace Caucus
open Classical
noncomputable section

def solo : Conflict := fun x y => x = y

theorem singleBallot (s : Committee) : full solo [0] s ↔ s 0 := by
  simp [full,solo]

theorem unchanged {s t : Profile} : district [] s t ↔ s = t :=
  ⟨fun h => funext fun j => h j (by simp),fun e j _ => congrFun e _⟩

theorem self (u : List Role) (s : Profile) : district u s s := fun _ _ => rfl

variable {n m : Nat} {p q : Vote}

theorem ballot.unanimous (h : ballot n p) (u : List Role) : ballot (n+1) (survey u p) := by
  rw [ballot]
  refine ⟨[0],solo,u,fun _ => p,⟨fun _ => rfl,fun _ _ e => Eq.symm e⟩,fun _ _ => h,?_⟩
  funext s
  simp only [session,survey,singleBallot]

theorem ballot.same (h : ballot n p) (e : ∀ s, p s ↔ q s) : ballot n q :=
  (show p = q from funext fun s => propext (e s)) ▸ h

theorem ballot.retain (h : ballot n p) : ballot (n+1) p :=
  (h.unanimous []).same fun s => ⟨fun b => b s (self _ _),fun b _ d => (unchanged.mp d) ▸ b⟩

theorem ballot.later (h : ballot n p) (e : n ≤ m) : ballot m p := by
  induction e with
  | refl => exact h
  | step _ t => exact t.retain

theorem always (n) : ballot n (fun _ => True) := by
  induction n with
  | zero =>
    rw [ballot]
    refine ⟨[],by simp,?_⟩
    funext s
    apply propext
    exact ⟨fun _ => ⟨⟨fun _ => mark 0,fun _ => 0,
      ⟨gift (),gift (),Unit,id,[],fun _ => Unit⟩,
      ⟨gift Unit,gift Unit,Type,id,[],fun _ => Type⟩,
      ⟨gift Type,gift Type,Type 1,id,[],fun _ => Type 1⟩,
      ⟨gift (Type 1),gift (Type 1),Type 2,id,[],fun _ => Type 2⟩⟩,by simp⟩,fun _ => trivial⟩
  | succ _ h => exact h.retain

def rivals : Conflict := fun _ _ => True

theorem veto {v : Roster} {s : Committee} (e : s 0) :
    full rivals (0::v.map Nat.succ) s ↔ ∀ i ∈ v, ¬s (i+1) := by
  constructor
  · intro b i h f
    have y := b.1 0 List.mem_cons_self (i+1) (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i,h,rfl⟩)) e f trivial
    omega
  intro b
  have fixed (x) (h : x ∈ 0::v.map Nat.succ) (u : s x) : x = 0 := by
    rcases List.mem_cons.mp h with f|f
    · exact f
    obtain ⟨i,p,rfl⟩ := List.mem_map.mp f
    exact (b i p u).elim
  exact ⟨fun x h y g d k _ => (fixed x h d).trans (fixed y g k).symm,
    fun _ _ => ⟨0,List.mem_cons_self,trivial,e⟩⟩

theorem review (v : Roster) (w : Nat → Vote) (h : ∀ i ∈ v, ballot n (w i)) :
    ballot (n+1) (fun s => ∀ i ∈ v, ¬ w i s) := by
  let a : Nat → Vote := fun i => match i with
    | 0 => fun _ => True
    | j+1 => w j
  rw [ballot]
  refine ⟨0::v.map Nat.succ,rivals,[],a,⟨fun _ => trivial,fun _ _ _ => trivial⟩,?_,?_⟩
  · intro i b
    rcases List.mem_cons.mp b with rfl|b
    · exact always n
    obtain ⟨j,c,rfl⟩ := List.mem_map.mp b
    exact h j c
  funext s
  apply propext
  constructor
  · intro u t d
    rw [← unchanged.mp d]
    exact (veto (v:=v) (s:=fun i => a i s) trivial).mpr u
  intro u
  exact (veto (s:=fun i => a i s) trivial).mp (u s (self _ _))

theorem ballot.against (h : ballot n p) : ballot (n+1) (fun s => ¬p s) :=
  (review [0] (fun _ => p) (by simp [h])).same fun _ => by simp

end
end Caucus
