import ColorBand

namespace TreeColors
noncomputable section
namespace Series

def lows : Nat → List Term
  | 0 => []
  | n+1 => (mark n,0) :: lows n

def signed (m : Term) : Int := if m.2 = 0 then -1 else 1

theorem lowMem {m : Term} {n} : m ∈ lows n ↔ ∃ i < n, m = (mark i,0) := by
  induction n with
  | zero => simp [lows]
  | succ n ih =>
    rw [lows,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,t,h⟩)
      · exact ⟨n,by omega,e⟩
      · exact ⟨i,by omega,h⟩
    rintro ⟨i,t,h⟩
    by_cases e : i = n
    · exact .inl (e ▸ h)
    exact .inr ⟨i,by omega,h⟩

theorem lowShape (n) : (lows n).Nodup ∧ (lows n).length = n := by
  induction n with
  | zero => simp [lows]
  | succ n ih =>
    rw [lows,List.nodup_cons,List.length_cons,ih.2]
    refine ⟨⟨?_,ih.1⟩,rfl⟩
    intro u
    obtain ⟨i,t,e⟩ := lowMem.mp u
    exact Nat.ne_of_lt (growing t) (congrArg Prod.fst e.symm)

theorem valid {n} (h : 1 ≤ n) : Fits n ((0,1)::lows n) signed := by
  refine ⟨List.nodup_cons.mpr ⟨?_,(lowShape n).1⟩,
    by simp only [List.length_cons,(lowShape n).2,Nat.le_refl],⟨_,List.mem_cons_self,rfl⟩,?_⟩
  · intro e
    obtain ⟨i,_,t⟩ := lowMem.mp e
    have : (1:Nat)=0 := congrArg Prod.snd t
    omega
  intro m u
  rcases List.mem_cons.mp u with rfl|e
  · exact ⟨h,by decide⟩
  obtain ⟨i,_,rfl⟩ := lowMem.mp e
  exact ⟨Nat.zero_le _,by simp [signed]⟩

theorem pure {k i} : part (mark i,0) k = if mark i = k then 1 else 0 := by
  simp only [part,ways]
  split <;> split <;> first | rfl | omega | (split <;> omega)

theorem absent {k} (h : ∀ i, mark i ≠ k) : ways 1 k = 0 := by
  simp only [ways]
  apply zeroList (Nat.zero_add _)
  intro x _
  have := h x
  split <;> first | rfl | (split <;> omega)

theorem exampleOrder {n} (h : 1 ≤ n) : Silent n (mark n) := by
  refine ⟨_,_,valid h,?_⟩
  intro k b
  simp only [coeff, List.map_cons,List.sum_cons]
  have u : signed (0,1) * (part (0,1) k : Int) = (ways 1 k : Int) := by simp [signed,part]
  rw [u]
  by_cases v : ∃ i, mark i = k
  · obtain ⟨i,rfl⟩ := v
    have t : i < n := Nat.lt_of_not_ge (fun z => Nat.not_le_of_gt b (Ramsey.weak growing z))
    have a : ways 1 (mark i) = 1 := by
      simpa using leading (i:=i) (d:=1) (by simpa using growing (Nat.lt_succ_self i))
    rw [a,single Int.zero_add Int.add_zero _ _ (mark i,0) (lowShape n).1
      (lowMem.mpr ⟨i,t,rfl⟩)]
    · simp [pure,signed]
    intro m e r
    obtain ⟨j,_,rfl⟩ := lowMem.mp e
    have d : mark j ≠ mark i := fun l => r (congrArg (fun b => (b,0)) l)
    simp [pure,d]
  have z (i) : mark i ≠ k := fun l => v ⟨i,l⟩
  rw [absent z,zeroList (Int.zero_add _)]
  · rfl
  intro m l
  obtain ⟨i,_,rfl⟩ := lowMem.mp l
  simp [pure,z i]

theorem strongest {n} (h : 1 ≤ n) : Peak (Silent n) (order n) :=
  hasPeak (fun _ t => Nat.le_of_lt (ceiling t)) ⟨_,exampleOrder h⟩

theorem climbs (d) : Increases (Vectors.finish d) := by
  induction d with
  | zero => exact fun _ _ a => Nat.succ_lt_succ a
  | succ d ih =>
    apply increasesOfStep
    intro k
    have v (j) : repeatOp (Vectors.finish d) j k ≤ repeatOp (Vectors.finish d) j (k+1) := by
      induction j with
      | zero => exact Nat.le_succ k
      | succ j s => exact Ramsey.weak ih s
    rw [Vectors.finish]
    exact Nat.lt_of_le_of_lt (v _) (Vectors.further _ _)

theorem lower {n} (h : 4 ≤ n) : PlotScale.unit n < order n := by
  apply Nat.lt_of_lt_of_le _ ((strongest (by omega : 1 ≤ n)).2 _ (exampleOrder (by omega)))
  cases n with
  | zero => omega
  | succ n =>
    rw [mark]
    have a := index n
    have e := Nat.le_mul_of_pos_right (n+2) (by omega : 0 < mark n)
    have v := Reactor.payoff h
    exact Nat.lt_of_lt_of_le (by omega : PlotScale.unit (n+1) < Vectors.finish (n+1) (n+1))
      (Ramsey.weak (climbs (n+1)) (by omega))

end Series

theorem thirtyEighthLarge : 256 ≤ thirtyEighthEntry :=
  Nat.le_trans thirtySeventhLarge (Nat.le_of_lt thirtyEighthWins)

namespace PlotScale
theorem thirtyNinthJump : unit thirtyEighthEntry < thirtyNinthEntry :=
  Series.lower (Nat.le_trans (by decide : 4 ≤ 256) thirtyEighthLarge)
end PlotScale

theorem thirtyNinthWins : thirtyEighthEntry < thirtyNinthEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) thirtyEighthLarge)) PlotScale.thirtyNinthJump

end
end TreeColors
