import ChimeVictory

/-! A finite-memory binary generator repeats a state. Measure a
particular stream by the first k for which its tail starting at k
has period k. A common return time gives a single-tap recurrence. -/
namespace Cadence
open Classical
noncomputable section


def abundant (s : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ s i

theorem thin {s} (h : abundant s) (f : Nat → Bool) :
    ∃ b, abundant (fun i => s i ∧ f i = b) := by
  by_cases u : abundant (fun i => s i ∧ f i = true)
  · exact ⟨_,u⟩
  have t : ∃ k, ¬ ∃ i, k ≤ i ∧ s i ∧ f i = true := Classical.not_forall.mp u
  obtain ⟨k,w⟩ := t
  refine ⟨false,fun n => ?_⟩
  obtain ⟨i,d,r⟩ := h (max k n)
  exact ⟨i,by omega,r,Bool.eq_false_iff.mpr (fun a => w ⟨i,by omega,r,a⟩)⟩

theorem windows (p : Nat → Bool) (k : Nat) :
    ∃ s, abundant s ∧ ∀ i j, s i → s j → ∀ r, r < k → p (i+r) = p (j+r) := by
  induction k with
  | zero =>
    refine ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩,?_⟩
    intros
    omega
  | succ k ih =>
    obtain ⟨s,h,d⟩ := ih
    obtain ⟨b,v⟩ := thin h (fun i => p (i+k))
    refine ⟨_,v,?_⟩
    rintro i j ⟨u,r⟩ ⟨w,q⟩ t a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|l
    · exact r.trans q.symm
    exact d i j u w t l

def agrees (p : Nat → Bool) (k : Nat) :=
  0 < k ∧ ∀ i, k ≤ i → p (i+k) = p i

def returns (p : Nat → Bool) (k : Nat) :=
  agrees p k ∧ ∀ u, agrees p u → k ≤ u

def common (k m : Nat) := 0 < m ∧ ∀ u, 0 < u → u ≤ k → ∃ j, m = u*j

def firstCommon (k m : Nat) := common k m ∧ ∀ v, common k v → m ≤ v

theorem again {p : Harmonics.Stream} {r a} (h : ∀ i, a ≤ i → p (i+r) = p i)
    (j i) (u : a ≤ i) : p (i+r*j) = p i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega),ih]

theorem back {p : Harmonics.Stream} (l : Harmonics.linear p) : ∃ k, agrees p k := by
  obtain ⟨k,t,w,b⟩ := l
  obtain ⟨s,u,v⟩ := windows p k
  obtain ⟨a,_,g⟩ := u 0
  obtain ⟨c,z,h⟩ := u (a+1)
  have d : ∀ j, ∀ r, r < k → p (a+j+r) = p (c+j+r) := by
    intro j
    induction j with
    | zero => exact v a c g h
    | succ j ih =>
      have eq : Harmonics.mix p (a+j) t = Harmonics.mix p (c+j) t := by
        clear v
        have all : ∀ t, Harmonics.inside k t →
            Harmonics.mix p (a+j) t = Harmonics.mix p (c+j) t := by
          intro t l
          induction t with
          | nil => rfl
          | cons x xs r =>
            rw [Harmonics.mix,Harmonics.mix,ih x (l x (by simp)),r (fun m p => l m (by simp [p]))]
        exact all _ w
      intro i m
      rw [show a+j.succ+i = a+j+(i+1) from by omega,show c+j.succ+i = c+j+(i+1) from by omega]
      rcases Nat.eq_or_lt_of_le m with rfl|r
      · rw [b,b,eq]
      exact ih _ r
  have kpos : ∀ i, a ≤ i → p (i+(c-a)) = p i := by
    intro i hi
    by_cases e : 0 < k
    · have m := d (i-a) 0 e
      rw [show a+(i-a)+0=i from by omega,show c+(i-a)+0=i+(c-a) from by omega] at m
      exact m.symm
    · have q : k = 0 := by omega
      subst k
      cases t with
      | nil => exact (b (i+(c-a))).trans (b i).symm
      | cons j js =>
        have := w j (by simp)
        omega
  refine ⟨(c-a)*(a+1),Nat.mul_pos (by omega) (by omega),?_⟩
  intro i u
  have := Nat.le_mul_of_pos_left (a+1) (show 0 < c-a from by omega)
  exact again kpos (a+1) i (by omega)

theorem someCommon (k) : ∃ m, common k m := by
  induction k with
  | zero => exact ⟨1,by decide,fun _ _ _ => by omega⟩
  | succ k ih =>
    obtain ⟨m,r,d⟩ := ih
    refine ⟨m*(k+1),Nat.mul_pos r (by omega),?_⟩
    intro i p q
    rcases Nat.eq_or_lt_of_le q with rfl|z
    · exact ⟨m,Nat.mul_comm _ _⟩
    obtain ⟨a,t⟩ := d i p (by omega)
    exact ⟨a*(k+1),by rw [t,Nat.mul_assoc]⟩

end
end Cadence
