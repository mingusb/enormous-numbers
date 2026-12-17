import ColorSeries

namespace TreeColors
noncomputable section
namespace Series

def band (t : Nat) := peak (fun i => mark i ≤ t)

theorem inBand {i x} (a : mark i ≤ x) (b : x < mark (i+1)) : band x = i := by
  obtain ⟨u,v⟩ := hasPeak (P:=fun r => mark r ≤ x) (b:=x)
    (fun r h => Nat.le_trans (Nat.le_of_lt (index r)) h) ⟨_,a⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun t =>
    Nat.not_le_of_gt b (Nat.le_trans (Ramsey.weak growing t) u))) (v _ a)

theorem empty {n p c} (f : Fits n p c) :
    ∃ i, n ≤ i ∧ i ≤ 2*n+1 ∧ ∀ m ∈ p, m.1 < mark i ∨ mark (i+1) ≤ m.1 := by
  apply Classical.byContradiction
  intro h
  have cover : List.range (n+2) ⊆ p.map (fun m => band m.1 - n) := by
    intro r u
    have e := List.mem_range.mp u
    apply List.mem_map.mpr
    apply Classical.byContradiction
    intro w
    apply h
    refine ⟨n+r,by omega,by omega,?_⟩
    intro m t
    by_cases k : mark (n+r) ≤ m.1
    · right
      apply Nat.le_of_not_gt
      intro l
      exact w ⟨m,t,by rw [inBand k l];omega⟩
    exact .inl (by omega)
  have d := List.nodup_range.length_le_of_subset cover
  rw [List.length_range,List.length_map] at d
  have := f.2.1
  omega

def top (i : Nat) (m : Term) := m.2 * mark i + m.1

theorem distinct {x y : Term} {i} (a : x.1 < mark i) (b : y.1 < mark i)
    (e : top i x = top i y) : x = y := by
  unfold top at e
  have t : x.2 = y.2 := by
    rcases Nat.lt_trichotomy x.2 y.2 with l|l|l
    · have v := Nat.mul_le_mul_right (mark i) (Nat.succ_le_of_lt l)
      rw [Nat.succ_mul] at v; omega
    · exact l
    have v := Nat.mul_le_mul_right (mark i) (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at v; omega
  rw [t] at e
  exact Prod.ext (by omega) t

theorem maximum {n p c} (f : Fits n p c) {i} (l : n ≤ i) :
    ∃ m ∈ p, m.1 < mark i ∧ top i m < mark (i+1) ∧
      ∀ x ∈ p, x.1 < mark i → top i x ≤ top i m := by
  let P := fun d => ∃ m ∈ p, m.1 < mark i ∧ top i m = d
  have b (d) (u : P d) : d < mark (i+1) := by
    obtain ⟨m,t,a,rfl⟩ := u
    have h := (f.2.2.2 m t).1
    have v := Nat.mul_le_mul_right (mark i) (by omega : m.2+1 ≤ i+2)
    rw [Nat.succ_mul] at v
    have k := gaps i
    unfold top
    omega
  obtain ⟨m,t,r⟩ := f.2.2.1
  have j := index i
  obtain ⟨⟨y,g,w,e⟩,z⟩ := hasPeak (P:=P) (fun _ h => Nat.le_of_lt (b _ h))
    ⟨_,m,t,by omega,rfl⟩
  exact ⟨y,g,w,b _ ⟨y,g,w,rfl⟩,fun x u v => e.symm ▸ z _ ⟨x,u,v,rfl⟩⟩

theorem detects {n p c} (f : Fits n p c) :
    ∃ k < mark (2*n+2), coeff p c k ≠ 0 := by
  obtain ⟨i,l,b,g⟩ := empty f
  obtain ⟨m,u,v,e,z⟩ := maximum f l
  refine ⟨top i m,Nat.lt_of_lt_of_le e (Ramsey.weak growing (by omega)),?_⟩
  unfold coeff
  rw [single Int.zero_add Int.add_zero _ _ m f.1 u]
  · have t : part m (top i m) = 1 := by
      unfold part top
      unfold top at e
      rw [ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel,leading (i:=i) (by omega)]
    simpa [t] using (f.2.2.2 m u).2
  intro x r h
  suffices part x (top i m) = 0 by simp [this]
  unfold part
  by_cases a : x.1 ≤ top i m
  · rw [ite_eq_left a]
    have w := (g x r).resolve_right (by omega)
    have k := Nat.lt_of_le_of_ne (z x r w) (fun t => h (distinct w v t))
    unfold top at k
    exact noWays (i:=i) (by unfold top;omega) (by omega)
  rw [ite_eq_right a]

theorem ceiling {n t} (h : Silent n t) : t < mark (2*n+2) := by
  obtain ⟨p,c,b,u⟩ := h
  obtain ⟨k,l,a⟩ := detects b
  exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt (fun e => a (u k e))) l

end Series

end
end TreeColors
