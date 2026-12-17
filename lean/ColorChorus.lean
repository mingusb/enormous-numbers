import ColorResetClock

namespace TreeColors
noncomputable section
namespace Chorus

abbrev Score := Nat → Nat → Nat → Nat → Prop
def fits (d w : Nat) (x : Rate) := ∀ i, i < d → x i < w
def beat (T : Score) (d w cut : Nat) (x y : Rate) :=
  fits d w x ∧ fits d w y ∧
  ∃ s, s < d ∧ ∀ i, i < d → i ≠ cut → T i s (x i) (y i)
def infinite (T : Score) (d w cut) :=
  ∃ z : Nat → Rate, ∀ t, beat T d w cut (z t) (z (t+1))
def conflict (T : Score) (d w) :=
  ¬infinite T d w d ∧ ∀ i, i < d → infinite T d w i
def lasts (T : Score) (d w k) :=
  ∃ z : Nat → Rate, ∀ t, t < k → beat T d w d (z t) (z (t+1))
def limit (n) := minimum fun k =>
  ∀ w, Machine.Output n w → ∀ T, conflict T n w → ¬lasts T n w k

end Chorus

def fiftyFourthEntry := Chorus.limit fiftyThirdEntry

namespace Chorus

variable {T : Score} {d w k : Nat}
theorem cycle {z : Nat → Rate} (h : ∀ t, t < k → beat T d w d (z t) (z (t+1)))
    {a b} (p : a < b) (q : b ≤ k) (e : Agree d (z a) (z b)) :
    infinite T d w d := by
  refine ⟨fun t => z (a+t%(b-a)),?_⟩
  intro t
  have l := Nat.mod_lt t (show 0 < b-a by omega)
  have g := h (a+t%(b-a)) (by omega)
  change beat T d w d (z _) (z (a+(t+1)%(b-a)))
  rw [← Nat.mod_add_mod t (b-a) 1]
  by_cases lt : t%(b-a)+1 < b-a
  · rw [Nat.mod_eq_of_lt lt,← Nat.add_assoc]
    exact g
  rw [show t%(b-a)+1=b-a by omega,Nat.mod_self,Nat.add_zero]
  rw [show a+t%(b-a)+1=b by omega] at g
  obtain ⟨u,v,s,c,f⟩ := g
  exact ⟨u,fun i hi => (e _ hi).symm ▸ v i hi,s,c,
    fun i hi y => (e _ hi).symm ▸ f i hi y⟩

theorem short (stop : ¬infinite T d w d) (h : lasts T d w k) (p : 0 < k) : k < w^d := by
  obtain ⟨z,v⟩ := h
  let row := fun i => (List.range d).map (z i)
  have diff : ((List.range (k+1)).map row).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro a b _ r lt eq
    exact stop (cycle v lt (Nat.le_of_lt_succ (List.mem_range.mp r))
      (fun i hi => List.map_inj_left.mp eq _ (List.mem_range.mpr hi)))
  have ub : ((List.range (k+1)).map row).length ≤
      (Partite.options (List.range w) d).length := by
    apply diff.length_le_of_subset
    intro r t
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
    have l := List.mem_range.mp m
    have u : fits d w (z i) := by
      by_cases e : i < k
      · exact (v i e).1
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (v a (by omega)).2.1
    let f := fun j => if j < d then z i j else z i 0
    by_cases a : 0 < d
    · have b (j) : f j ∈ List.range w := by
        apply List.mem_range.mpr
        unfold f
        split
        · exact u _ (by assumption)
        exact u _ a
      rw [show row i = (List.range d).map f by
        exact List.map_inj_left.mpr fun j r => (ite_eq_left (List.mem_range.mp r)).symm]
      simpa using Partite.pack f b (List.range d)
    simp [row,Nat.eq_zero_of_not_pos a,Partite.options]
  simp [Partite.total] at ub
  exact ub

end Chorus

end
end TreeColors
