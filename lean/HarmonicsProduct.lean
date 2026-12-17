import HarmonicsMix

namespace Harmonics
open Classical
noncomputable section

def multiply (k l : Nat) (a b : List Nat) :=
  a.map (fun j => l+j) ++ (b.map (fun j => k+j) ++ cross a b)

theorem safe {k l a b} (ha : inside k a) (hb : inside l b) :
    inside (k+l) (multiply k l a b) := by
  intro j e
  simp only [multiply,List.mem_append,List.mem_map,cross,List.mem_flatMap] at e
  rcases e with ⟨v,t,rfl⟩ | ⟨v,t,rfl⟩ | ⟨u,v,w,z,rfl⟩
  · have := ha _ t
    omega
  · have := hb _ t
    omega
  have := ha _ v
  have := hb _ z
  omega

theorem combined {k l a b p} (h : plays p k a ∨ plays p l b) :
    plays p (k+l) (multiply k l a b) := by
  intro i
  rw [multiply,plus,plus,delayed,delayed,expanded]
  rcases h with h|h
  · have e : batch a p = fun i => p (i+k) := funext fun j => (h j).symm
    rw [commute,e,spread,← h,Nat.add_comm k l,Nat.add_assoc]
    simp
  have e : batch b p = fun i => p (i+l) := funext fun j => (h j).symm
  rw [e,spread,← h,Nat.add_assoc]
  generalize mix p (i+l) a = f
  cases f <;> cases p (i+(k+l)) <;> rfl

def small (B : Bank) := ∃ l : List Stream, ∀ p, B p → p ∈ l

theorem united (l : List Stream) :
    ∃ k t, inside k t ∧ ∀ p ∈ l, linear p → plays p k t := by
  induction l with
  | nil => exact ⟨0,[],by simp [inside],by simp⟩
  | cons p s ih =>
    obtain ⟨k,a,ha,wa⟩ := ih
    by_cases h : linear p
    · obtain ⟨j,b,hb,wb⟩ := h
      refine ⟨_,_,safe ha hb,?_⟩
      intro q m u
      apply combined
      rcases List.mem_cons.mp m with e|v
      · subst q
        exact .inr wb
      exact .inl (wa _ v u)
    refine ⟨k,a,ha,?_⟩
    intro q m u
    exact wa _ ((List.mem_cons.mp m).resolve_left (fun e => h (e ▸ u))) u

theorem minimal {P : Nat → Prop} (p : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,h⟩ := p
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases w : ∃ j, j < k ∧ P j
    · obtain ⟨j,e,q⟩ := w
      exact ih j e q
    exact ⟨k,h,fun j q => Nat.le_of_not_gt fun t => w ⟨j,t,q⟩⟩

theorem optimal {B} (h : small B) :
    score B (order B) ∧ ∀ j, score B j → order B ≤ j := by
  obtain ⟨l,g⟩ := h
  obtain ⟨k,a,u,p⟩ := united l
  have e := minimal (P:=score B) ⟨k,a,u,fun t w => p t (g _ w)⟩
  rw [order,dite_eq_left e]
  exact choose_spec e

end
end Harmonics
