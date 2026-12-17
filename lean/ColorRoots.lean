import ColorTorsion

namespace TreeColors
noncomputable section
namespace Abelian

def rank (r : Nat) : Shape → Nat
  | [] => 0
  | a::s => if r < a then rank r s + 1 else rank r s

def roots : (s : Shape) → Nat → List (space s)
  | [],_ => [()]
  | a::s,r =>
    let l := roots s r
    let z := l.map (Prod.mk (nilAt a))
    if h : r < a then z ++ l.map (Prod.mk (high h)) else z

theorem number (s r) : (roots s r).length = 2^rank r s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (if h : r < a then (roots s r).map (Prod.mk (nilAt a)) ++ (roots s r).map (Prod.mk (high h))
      else (roots s r).map (Prod.mk (nilAt a))).length = _
    by_cases h : r < a
    · simp [rank,h,ih,Nat.pow_succ,Nat.mul_two]
    simp [rank,h,ih]

theorem uniqueMap {A B : Type} (l : List A) (f : A → B) (u : ∀ a b, f a = f b → a = b)
    (d : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (d.imp (fun a e => a (u _ _ e)))

theorem distinct (s r) : (roots s r).Nodup := by
  induction s with
  | nil => exact (show [()].Nodup by simp)
  | cons a s ih =>
    have t (x : Cyc a) : ((roots s r).map (Prod.mk x)).Nodup :=
      uniqueMap _ _ (fun _ _ e => congrArg Prod.snd e) ih
    change (if h : r < a then (roots s r).map (Prod.mk (nilAt a)) ++ (roots s r).map (Prod.mk (high h))
      else (roots s r).map (Prod.mk (nilAt a))).Nodup
    split
    · rename_i h
      refine List.nodup_append.mpr ⟨t _,t _,?_⟩
      intro x m y b e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      have u : 0 = 2^(a-1) := congrArg Fin.val (congrArg Prod.fst e)
      exact Nat.ne_of_lt (Nat.pow_pos (by decide)) u
    exact t _

theorem enumerates (s r) (x : space s) : x ∈ roots s r ↔ Torsion s r x := by
  induction s with
  | nil => exact ⟨fun _ => ⟨rfl,(),rfl⟩,fun _ => List.mem_cons_self⟩
  | cons a s ih =>
    obtain ⟨x,y⟩ := x
    rw [split]
    change (x,y) ∈ (if h : r < a then (roots s r).map (Prod.mk (nilAt a)) ++ (roots s r).map (Prod.mk (high h))
      else (roots s r).map (Prod.mk (nilAt a))) ↔ _
    constructor
    · intro b
      split at b
      · rename_i h
        rcases List.mem_append.mp b with m|m
        · obtain ⟨u,q,e⟩ := List.mem_map.mp m
          cases e
          exact ⟨specialZero ..,(ih _).mp q⟩
        obtain ⟨u,q,e⟩ := List.mem_map.mp m
        cases e
        exact ⟨specialHigh h,(ih _).mp q⟩
      obtain ⟨u,q,e⟩ := List.mem_map.mp b
      cases e
      exact ⟨specialZero ..,(ih _).mp q⟩
    rintro ⟨b,t⟩
    have q := (ih _).mpr t
    rcases casesSpecial b with rfl|⟨h,rfl⟩
    · have m : (nilAt a,y) ∈ (roots s r).map (Prod.mk (nilAt a)) := List.mem_map.mpr ⟨y,q,rfl⟩
      split
      · exact List.mem_append_left _ m
      exact m
    rw [dite_eq_left h]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨y,q,rfl⟩)

theorem obstruct {s t} (m : Fits s t) (r : Nat) : rank r s ≤ rank r t := by
  obtain ⟨f,z,g,k⟩ := m
  have l : (roots s r).map f ⊆ roots t r := by
    intro i b
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp b
    exact (enumerates ..).mpr (preserve z g ((enumerates ..).mp h))
  have u := (uniqueMap _ _ k (distinct s r)).length_le_of_subset l
  rw [List.length_map,number,number] at u
  exact (Nat.pow_le_pow_iff_right (by decide)).mp u

end Abelian

end
end TreeColors
