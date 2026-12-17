import ParityCoverage

namespace Parity
open Classical
noncomputable section

open Caucus (Field)

def inspects (n : Nat) (f : Field) :=
  ∀ i : Port, pool n (fun s => realize (s.1 i) = f (decode s.2))

theorem reads {f} (h : f ∈ Caucus.fields) (n) : inspects n f := by
  intro i
  obtain ⟨g,w,e⟩ := coverage f h
  apply (first (p:=matchSample i g) (.inl ⟨_,_,w,rfl⟩) n).same
  intro s
  rw [← e]
  exact ⟨congrArg realize,unique⟩

theorem fresh (a : Port) : ∃ b c : Port, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_cases e : a = 0
  · subst a;exact ⟨1,2,by decide⟩
  by_cases d : a = 1
  · subst a;exact ⟨0,2,by decide⟩
  exact ⟨0,1,e,d,by decide⟩

theorem inspects.fork {n f g} (u : inspects n f) (v : inspects n g) :
    inspects (n+1) (fun t => Caucus.bond (f t) (g t)) := by
  intro i
  obtain ⟨j,k,x,y,z⟩ := fresh i
  have w := first (p:=joined i j k) (.inr (.inr ⟨_,_,_,rfl⟩)) n
  apply ((w.times ((u j).times (v k))).image [j,k] false).same
  intro s
  constructor
  · rintro ⟨t,⟨e,c⟩,a,b,d⟩
    have m := e i (by simp [x,y])
    change t.1 i = _ at a
    simp only [m,c rfl,a,← b,← d]
    rfl
  intro a
  let r : Port → Key := fun l => if l = j then repr (f (decode s.2))
    else if l = k then repr (g (decode s.2)) else s.1 l
  refine ⟨(r,s.2),⟨?_,fun _ => rfl⟩,?_,?_,?_⟩
  · intro b h
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp [r,h.1,h.2]
  · simp only [joined,r,x,y,Ne.symm z,↓reduceIte]
    rw [← reflectPair]
    exact unique (a.trans (realized _).symm)
  · simp [r]
  simp [r,Ne.symm z]

theorem index {n f} (h : f ∈ Caucus.dictionary n) : inspects n f := by
  induction n generalizing f with
  | zero => exact reads h _
  | succ n ih =>
    rw [Caucus.dictionary.eq_2] at h
    rcases List.mem_append.mp h with u|u
    · exact reads u _
    obtain ⟨x,a,u⟩ := List.mem_flatMap.mp u
    obtain ⟨y,b,rfl⟩ := List.mem_map.mp u
    exact (ih a).fork (ih b)

end
end Parity
