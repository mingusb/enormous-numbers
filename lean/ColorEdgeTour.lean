import ColorQuotes

namespace TreeColors
noncomputable section
namespace Loops

inductive Walk (m : Nat) : Nat → List Nat → Prop
  | start : Walk m 0 []
  | take {v L t} : Walk m v L → t < 2*m →
      t%m = v → Walk m (t/2) (t::L)

def covers (m k : Nat) :=
  ∃ L, Walk m 0 L ∧ L.length = k ∧ ∀ t, t < 2*m → t ∈ L
def length (m) := minimum (covers m)
def windows (n) := length (2^Quotes.cost n)

end Loops

def seventyFirstEntry := Loops.windows seventiethEntry

namespace Loops

def seen (L : List Nat) (t : Nat) : Nat := if t ∈ L then 1 else 0
def mark (a b : Nat) : Nat := if a = b then 1 else 0

structure Valid (m v : Nat) (L : List Nat) : Prop where
  walk : Walk m v L
  distinct : L.Nodup
  inside : v < m
  prefer : ∀ i, i < m → i ∈ L → m+i ∈ L
  flow : ∀ i, i < m →
    seen L i + seen L (m+i) + mark v i =
    seen L (2*i) + seen L (2*i+1) + mark 0 i

theorem add {t L} (h : t ∉ L) (i : Nat) :
    seen (t::L) i = seen L i + mark t i := by
  by_cases p : t=i
  · subst t; simp [seen,mark,h]
  · simp [seen,mark,p,Ne.symm p]

theorem outflow {m v t : Nat} (a : t < 2*m) (b : t%m=v) {i} (h : i < m) :
    mark t i + mark t (m+i) = mark v i := by
  by_cases w : t < m
  · rw [Nat.mod_eq_of_lt w] at b
    unfold mark;split <;> split <;> split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at b
    unfold mark;split <;> split <;> split <;> omega

theorem inflow (t i : Nat) :
    mark t (2*i) + mark t (2*i+1) = mark (t/2) i := by
  unfold mark;split <;> split <;> split <;> omega

theorem take {m v L t} (p : Valid m v L) (a : t < 2*m) (b : t%m=v)
    (c : t ∉ L) (d : t < m → m+t ∈ L) : Valid m (t/2) (t::L) := by
  refine ⟨.take p.walk a b, List.nodup_cons.mpr ⟨c,p.distinct⟩, by omega, ?_, ?_⟩
  · intro i h u
    apply List.mem_cons.mpr
    rcases List.mem_cons.mp u with e | e
    · subst i;exact Or.inr (d h)
    · exact Or.inr (p.prefer i h e)
  · intro i h
    rw [add c, add c, add c, add c]
    have := outflow a b h
    have := inflow t i
    have := p.flow i h
    omega

theorem within {m v L} (p : Walk m v L) {j : Nat} (h : j ∈ L) : j < 2*m := by
  induction p with
  | start => cases h
  | take _ a _ ih =>
    rcases List.mem_cons.mp h with e|e
    · rw [e]; exact a
    · exact ih e

theorem size {m v L} (p : Valid m v L) : L.length ≤ 2*m := by
  have s : L ⊆ List.range (2*m) := fun _ h => List.mem_range.mpr (within p.walk h)
  have d := p.distinct.length_le_of_subset s
  rw [List.length_range] at d
  exact d

theorem finish {m v L} (p : Valid m v L) (left : v ∈ L) :
    v = 0 ∧ ∀ j, j < 2*m → j ∈ L := by
  have a := p.inside
  have cap (j : Nat) : seen L j ≤ 1 := by unfold seen;split <;> omega
  have one {j} (h : j ∈ L) : seen L j = 1 := by simp [seen,h]
  have z : v = 0 := by
    have f := p.flow v a
    rw [one left,one (p.prefer v a left),show mark v v = 1 by simp [mark]] at f
    have u := cap (2*v)
    have w := cap (2*v+1)
    unfold mark at f
    split at f <;> omega
  refine ⟨z,?_⟩
  subst v
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro b
    by_cases h : j=0
    · exact h ▸ left
    have c : j/2 < m := by omega
    have x := ih (j/2) (by omega) (by omega)
    have y := p.prefer (j/2) c x
    have f := p.flow (j/2) c
    rw [one x,one y] at f
    have u := cap (2*(j/2))
    have w := cap (2*(j/2)+1)
    have r : seen L j = 1 := by
      rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
      · exact (congrArg (seen L) e).trans (by omega)
      · exact (congrArg (seen L) e).trans (by omega)
    unfold seen at r
    split at r <;> first | assumption | contradiction

theorem full {m v L} (p : Valid m v L) (fuel : Nat) (h : 2*m < L.length+fuel) :
    covers m (2*m) := by
  induction fuel generalizing L v with
  | zero => have := size p;omega
  | succ k ih =>
    have a := p.inside
    by_cases q : m+v ∈ L
    · by_cases w : v ∈ L
      · obtain ⟨z,r⟩ := finish p w
        subst v
        have e : List.range (2*m) ⊆ L :=
          fun _ ht => r _ (List.mem_range.mp ht)
        have t := List.nodup_range.length_le_of_subset e
        rw [List.length_range] at t
        exact ⟨L,p.walk,Nat.le_antisymm (size p) t,r⟩
      · exact ih (take p (by omega) (Nat.mod_eq_of_lt a) w (fun _ => q))
          (by rw [List.length_cons];omega)
    · exact ih (take p (by omega) (by rw [Nat.add_mod_left,Nat.mod_eq_of_lt a]) q
        (by intro hh;omega)) (by rw [List.length_cons];omega)

theorem sharp {m} (h : 0 < m) : length m = 2*m := by
  have p : Valid m 0 [] := ⟨.start,.nil,h,by simp,by simp [seen]⟩
  have w := full p (2*m+1) (by simp)
  obtain ⟨⟨L,_,e,c⟩,s⟩ := minimumSpec (P:=covers m) ⟨_,w⟩
  have b : List.range (2*m) ⊆ L := fun _ u => c _ (List.mem_range.mp u)
  have d := List.nodup_range.length_le_of_subset b
  rw [List.length_range,e] at d
  exact Nat.le_antisymm (s _ w) d

theorem lower {n} (h : 4 ≤ n) :
    repeatOp PlotScale.unit (Plans.haul n) n < windows n := by
  have x := Quotes.lower h
  have y := Nat.lt_two_pow_self (n:=Quotes.cost n)
  unfold windows
  rw [sharp (by omega)]
  omega
end Loops

theorem seventiethLarge : 256 ≤ seventiethEntry :=
  Nat.le_trans sixtyNinthLarge (Nat.le_of_lt seventiethWins)

namespace PlotScale
theorem seventyFirstJump :
    repeatOp unit (Plans.haul seventiethEntry) seventiethEntry < seventyFirstEntry :=
  Loops.lower (Nat.le_trans (by decide) seventiethLarge)
end PlotScale

theorem seventyFirstWins : seventiethEntry < seventyFirstEntry := by
  have h := seventiethLarge
  have b : seventiethEntry < Plans.haul seventiethEntry := Stair.grows _ _ (by omega)
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Plans.haul seventiethEntry))
    PlotScale.seventyFirstJump

end
end TreeColors
