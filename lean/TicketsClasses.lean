import TicketsWords

namespace Tickets
open Classical
noncomputable section

def future (L : Language) (u : Word) : Language := fun z => L (u++z)

variable {L : Language} {r s : List Word} {u v : Word} {n : Nat}

theorem same.futureEq (a : same L u v) : future L u = future L v :=
  funext fun z => propext (a z)

theorem representatives.clean (h : representatives L r) :
    (r.map (future L)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp _ h.2
  intro u v a b
  exact a fun z => Iff.of_eq (congrFun b z)

theorem representatives.exactly (h : representatives L r) (k : representatives L s) :
    r.length ≤ s.length := by
  have subset : r.map (future L) ⊆ s.map (future L) := by
    intro p g
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp g
    obtain ⟨v,j,d⟩ := k.1 w
    exact List.mem_map.mpr ⟨_,j,d.futureEq.symm⟩
  simpa using h.clean.length_le_of_subset subset

theorem minimum (h : representatives (readable n) r) : memory n = r.length := by
  have e : ∃ s, representatives (readable n) s := ⟨r,h⟩
  rw [memory,dite_eq_left e]
  exact Nat.le_antisymm ((choose_spec e).exactly h) (h.exactly (choose_spec e))

theorem unchanged (a : same L u v) (w : Word) : same L (u++w) (v++w) := by
  intro z
  simpa only [List.append_assoc] using a (w++z)

theorem status (a : same L u v) : L u ↔ L v := by simpa using a []

theorem concatenate : readable n (u++v) ↔
    readable n u ∧ readable n v ∧ ∀ j ∈ u, j ∉ v := by
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨a,b,c⟩ := List.nodup_append.mp h
    exact ⟨⟨a,fun j x => p j (List.mem_append_left _ x)⟩,
      ⟨b,fun j x => p j (List.mem_append_right _ x)⟩,fun j g e => c _ g _ e rfl⟩
  rintro ⟨⟨a,p⟩,⟨b,q⟩,c⟩
  refine ⟨List.nodup_append.mpr ⟨a,b,?_⟩,fun i h =>
    (List.mem_append.mp h).elim (p _) (q _)⟩
  rintro j d _ e rfl
  exact c j d e

def agree (u v : Word) := ∀ j, j ∈ u ↔ j ∈ v

theorem equivalent (p : readable n u) (q : readable n v) :
    same (readable n) u v ↔ agree u v := by
  constructor
  · intro h i
    have t := h [i]
    rw [concatenate,concatenate] at t
    have a : (∀ w : Word, (∀ j ∈ w, j ∉ [i]) ↔ i ∉ w) := by
      intro w
      simp only [List.mem_singleton]
      exact ⟨fun b d => b _ d rfl,fun b j d e => b (e ▸ d)⟩
    rw [a,a] at t
    by_cases g : i < n
    · have r : readable n [i] := by simp [readable,g]
      simp only [p,q,r,true_and] at t
      exact ⟨fun x => Classical.byContradiction fun y => t.mpr y x,
        fun x => Classical.byContradiction fun y => t.mp y x⟩
    exact iff_of_false (fun e => g (p.2 i e)) (fun e => g (q.2 i e))
  intro h w
  rw [concatenate,concatenate]
  exact ⟨fun x => ⟨q,x.2.1,fun j t => x.2.2 j ((h j).mpr t)⟩,
    fun x => ⟨p,x.2.1,fun j t => x.2.2 j ((h j).mp t)⟩⟩

end
end Tickets
