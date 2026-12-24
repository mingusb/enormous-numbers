import TreeCount
namespace TreeTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Ops
set_option linter.unusedSimpArgs false
set_option pp.proofs false

theorem bump (z : RAM) (h : Ready z) (bounds : z.v ≤ z.w)
    (legal : Fits (cap z.mem) (dig z.mem) z.v z.w) :
    ∃ w g skip, Proc 154 z skip (bumped z w g) ∧ Change z.mem g z.v z.w skip := by
  by_cases a : z.w = z.v
  · exact ⟨z.w,z.mem,true,exhausted z h a,a.symm ▸ (show Change z.mem z.mem z.v z.v true from Change.zero _ _)⟩
  have lt : z.v < z.w := by omega
  let i := z.w-1
  have e : z.w = i+1 := by dsimp [i]; omega
  have lo : z.v ≤ i := by omega
  have atMost := legal i lo (by omega)
  rcases Nat.eq_or_lt_of_le atMost with eq|below
  · let y := bumped z i (putD z.mem i 0)
    have legal' : Fits (cap y.mem) (dig y.mem) y.v y.w := by
      intro j jl ju
      change j < i at ju
      change dig (putD z.mem i 0) j ≤ cap (putD z.mem i 0) j
      rw [cap_put,dig_keep _ _ _ _ (by omega)]
      exact legal _ jl (by omega)
    obtain ⟨w,g,s,t,c⟩ := bump y ⟨⟨rfl,rfl⟩,rfl⟩ lo legal'
    refine ⟨w,g,s,(bumpNext z h lt eq).proc t,?_⟩
    rw [e]
    exact Change.carry lo eq c
  · refine ⟨i,_,false,bumpInc z h lt below,?_⟩
    exact (show Change z.mem (putD z.mem i (dig z.mem i+1)) z.v z.w false by
      rw [e] at legal ⊢; exact Change.increase legal lo below)
termination_by z.w
decreasing_by change i < z.w;omega

theorem Change.transfer {f g c : Mem} {b e : Nat} {s : Bool} (ch : Change f g b e s)
    (eq : Same (cap f) c b e) :
    Fits c (dig g) b e ∧ Same (cap g) c b e ∧
    (if s then room c (dig f) b e = 0 else room c (dig f) b e = room c (dig g) b e + 1) := by
  have eq' : Same (cap g) c b e := ch.capacities.symm ▸ eq
  have mv := ch.progress
  unfold count at mv
  rw [sameRoom eq (d:=dig f) (fun _ _ _ => rfl),sameRoom eq' (d:=dig g) (fun _ _ _ => rfl)] at mv
  exact ⟨fun j l u => (eq' _ l u) ▸ ch.fits j l u,eq',mv⟩

end Ops
#print axioms Ops.bump
#print axioms Ops.Change.transfer

end TreeTape
