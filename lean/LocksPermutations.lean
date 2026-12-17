import LocksExchange

/-! Insert one new place at a time. The image of the last place
selects the block of the list and removing its swap recovers
the previous arrangement. -/
namespace Locks
open Classical
noncomputable section

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def swap (i j : Nat) (f : Motion) : Motion := fun x => exchange i j (f x)

def arrangements : Nat → List Motion
  | 0 => [id]
  | n+1 => (List.range (n+1)).flatMap fun j => (arrangements n).map (swap n j)

def acts (n : Nat) (f : Motion) :=
  (∀ i j, f i = f j → i = j) ∧ ∀ i, n ≤ i → f i = i

variable {n : Nat} {f : Motion}

theorem restore (i j x : Nat) : exchange i j (exchange i j x) = x := by
  by_cases u : x = i
  · subst x
    by_cases d : j = i <;> simp [exchange,d]
  by_cases v : x = j
  · subst x
    simp [exchange,u]
  simp [exchange,u,v]

theorem undo (i j : Nat) (f) : swap i j (swap i j f) = f := funext fun _ => restore _ _ _

theorem acts.weaken (a : acts n f) : acts (n+1) f :=
  ⟨a.1,fun i h => a.2 i (by omega)⟩

theorem acts.swap {i j} (a : acts n f) (u : i < n) (v : j < n) : acts n (Locks.swap i j f) := by
  constructor
  · intro x y e
    exact a.1 _ _ ((restore i j (f x)).symm.trans
      ((congrArg (exchange i j) e).trans (restore i j (f y))))
  intro k h
  simp [Locks.swap,a.2 k h,exchange,show k ≠ i from by omega,show k ≠ j from by omega]

theorem acts.bound (a : acts n f) (i) (d : i < n) : f i < n := by
  apply Nat.lt_of_not_ge
  intro h
  have := a.1 (f i) i (a.2 _ h)
  omega

theorem all (n : Nat) (f : Motion) : f ∈ arrangements n ↔ acts n f := by
  induction n generalizing f with
  | zero =>
    rw [arrangements,List.mem_singleton]
    exact ⟨fun h => by rw [h]; exact ⟨fun _ _ d => d,fun _ _ => rfl⟩,
      fun t => funext fun i => t.2 i (Nat.zero_le _)⟩
  | succ n ih =>
    rw [arrangements]
    constructor
    · intro u
      obtain ⟨i,h,w⟩ := List.mem_flatMap.mp u
      obtain ⟨p,v,rfl⟩ := List.mem_map.mp w
      exact ((ih p).mp v).weaken.swap (Nat.lt_succ_self _) (List.mem_range.mp h)
    intro h
    have b := h.bound n (Nat.lt_succ_self _)
    have d : acts n (swap n (f n) f) := by
      have g := h.swap (Nat.lt_succ_self _) b
      refine ⟨g.1,fun i u => ?_⟩
      rcases Nat.eq_or_lt_of_le u with rfl|l
      · by_cases w : f n = n <;> simp [swap,exchange,w]
      exact g.2 i l
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr b,List.mem_map.mpr
      ⟨_,(ih _).mpr d,undo _ _ _⟩⟩

theorem last {n} (i) (h : f ∈ arrangements n) : swap n i f n = i := by
  have g := (all _ _).mp h
  simp [swap,g.2 n (Nat.le_refl _),exchange]

theorem noRepeat (n) : (arrangements n).Nodup := by
  induction n with
  | zero => simp [arrangements]
  | succ n ih =>
    rw [arrangements,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      apply (List.nodup_iff_pairwise_ne.mp ih).imp
      intro f g e d
      exact e ((undo n i f).symm.trans ((congrArg (swap n i) d).trans (undo n i g)))
    apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
    intro i j d f h g u e
    obtain ⟨a,c,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,q,rfl⟩ := List.mem_map.mp u
    exact d ((last i c).symm.trans ((congrFun e n).trans (last j q)))

theorem many (n) : (arrangements n).length = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (l : List Nat) :
        (l.flatMap fun i => (arrangements n).map (swap n i)).length =
          l.length * factorial n := by
      induction l with
      | nil => simp
      | cons i l d => simp [List.flatMap_cons,ih,d,Nat.succ_mul,Nat.add_comm]
    rw [arrangements,h,List.length_range,factorial]

end
end Locks
