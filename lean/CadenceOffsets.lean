import CadenceReturns

namespace Cadence
open Classical
noncomputable section


open Harmonics

def subject (p : Stream) := bank p ∧ linear p

theorem scale (l : List Stream) :
    ∃ p k, subject p ∧ returns p k ∧ ∀ q ∈ l, subject q → ∃ j, agrees q j ∧ j ≤ k := by
  induction l with
  | nil =>
    have u := pulseLinear Chime.delay
    obtain ⟨k,t⟩ := minimal (back u)
    exact ⟨_,_,⟨twoDelays.1,u⟩,t,by simp⟩
  | cons q l ih =>
    obtain ⟨p,k,w,r,a⟩ := ih
    by_cases d : subject q
    · obtain ⟨j,s⟩ := minimal (back d.2)
      rcases Nat.le_total j k with m|m
      · refine ⟨p,k,w,r,?_⟩
        intro g u v
        rcases List.mem_cons.mp u with rfl|b
        · exact ⟨_,s.1,m⟩
        exact a g b v
      refine ⟨q,j,d,s,?_⟩
      intro g u v
      rcases List.mem_cons.mp u with rfl|b
      · exact ⟨_,s.1,Nat.le_refl j⟩
      obtain ⟨t,f,e⟩ := a g b v
      exact ⟨_,f,Nat.le_trans e m⟩
    refine ⟨p,k,w,r,?_⟩
    intro g u v
    rcases List.mem_cons.mp u with rfl|b
    · exact absurd v d
    exact a g b v

theorem offsets :
    ∃ p k m, bank p ∧ returns p k ∧ firstCommon k m ∧ demand ≤ k+m := by
  obtain ⟨l,s⟩ := finiteBank
  obtain ⟨p,k,u,r,d⟩ := scale l
  obtain ⟨m,g⟩ := minimal (someCommon k)
  refine ⟨p,k,m,u.1,r,g,minimum.2 _ ⟨[k],?_,?_⟩⟩
  · exact fun j t => by
      have l := g.1.1
      simp at t
      omega
  intro q v w i
  obtain ⟨t,h,a⟩ := d q (s q v) ⟨v,w⟩
  obtain ⟨j,b⟩ := g.1.2 t h.1 a
  rw [← Nat.add_assoc,b,again h.2 j _ (by omega)]
  simp [mix]

end
end Cadence
