import ColorBinary

namespace TreeColors
open Classical
noncomputable section
namespace Binary
open Dual Ramsey

structure Visits (f : Rate) (m r : Nat) : Prop where
  bound : ∀ i, i < 2^m → f i < 2^r
  first : ∀ y, y < 2^r → ∃ i, i < 2^m ∧ f i = y ∧ ∀ t, t < i → f t < y

variable {k m L r t : Nat} {c : Rate}

theorem firstHalf (h : Visits (applyBits c m) m r) {y} (a : y < 2^r) :
    ∃ i, i < 2^(m+1) ∧ applyBits c (m+1) i = y ∧
        ∀ t, t < i → applyBits c (m+1) t < y := by
  obtain ⟨i,p,e,u⟩ := h.first y a
  exact ⟨i,Nat.lt_trans p (up (Nat.lt_succ_self _)),
    (low c p (Nat.le_succ _)).trans e,fun t b => by
      rw [low c (Nat.lt_trans b p) (Nat.le_succ _)];exact u t b⟩

theorem stays (h : Visits (applyBits c m) m r) (b : c m < 2^r) :
    Visits (applyBits c (m+1)) (m+1) r := by
  refine ⟨?_,fun _ => firstHalf h⟩
  intro i l
  rw [applyBits]
  rw [Nat.pow_succ] at l
  split
  · exact h.bound i ‹_›
  exact Nat.xor_lt_two_pow b (h.bound _ (by omega))

theorem opens (h : Visits (applyBits c m) m r) (b : c m = 2^r) :
    Visits (applyBits c (m+1)) (m+1) (r+1) := by
  have a (i) (p : i < 2^m) : applyBits c (m+1) (2^m+i) =
      2^r + applyBits c m i := by
    rw [applyBits,ite_eq_right (by omega),Nat.add_sub_cancel_left,b,xorRise (h.bound i p)]
  constructor
  · intro i l
    rw [Nat.pow_succ] at l ⊢
    by_cases u : i < 2^m
    · rw [low c u (Nat.le_succ _)]
      have := h.bound i u;omega
    have g : i-2^m < 2^m := by omega
    have := h.bound _ g
    have eq := a _ g
    rw [Nat.add_sub_cancel' (by omega)] at eq
    omega
  intro y l
  by_cases u : y < 2^r
  · exact firstHalf h u
  rw [Nat.pow_succ] at l
  obtain ⟨i,g,e,p⟩ := h.first (y-2^r) (by omega)
  refine ⟨2^m+i,by rw [Nat.pow_succ];omega,by rw [a i g,e];omega,?_⟩
  intro t f
  by_cases z : t < 2^m
  · rw [low c z (Nat.le_succ _)]
    have := h.bound t z;omega
  have v := p (t-2^m) (by omega)
  have eq := a (t-2^m) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at eq
  omega

theorem Basis.ordered (B : Basis k m) {i j} (a : i < j) (b : j < k) :
    B.pos i < B.pos j := by
  apply Nat.lt_of_not_ge
  intro e
  have u := B.pivot j b
  have v : 2^i < 2^j := up a
  rcases Nat.eq_or_lt_of_le e with d|d
  · rw [d,B.pivot _ (by omega)] at u;omega
  have := B.early i (by omega) _ d
  omega

def Crossed (B : Basis k m) (t r : Nat) :=
  r ≤ k ∧ (∀ i, i < r → B.pos i < t) ∧ (∀ i, r ≤ i → i < k → t ≤ B.pos i)

theorem visit (B : Basis k m) (t : Nat) (a : t ≤ m) :
    ∃ r, Crossed B t r ∧ Visits (applyBits B.col t) t r := by
  induction t with
  | zero =>
    refine ⟨0,⟨Nat.zero_le _,by simp,fun _ _ _ => Nat.zero_le _⟩,fun _ _ => by simp [applyBits],?_⟩
    intro y b
    exact ⟨0,by decide,by simp [applyBits];omega,by simp⟩
  | succ t ih =>
    obtain ⟨r,⟨l,c,d⟩,h⟩ := ih (by omega)
    by_cases u : r < k
    · have z := d r (Nat.le_refl _) u
      rcases Nat.eq_or_lt_of_le z with e|e
      · refine ⟨r+1,⟨u,?_,?_⟩,opens h (e.symm ▸ B.pivot r u)⟩
        · intro i o
          by_cases q : i=r
          · subst i;omega
          exact Nat.lt_succ_of_lt (c i (by omega))
        intro i o v
        have := B.ordered (by omega : r < i) v
        omega
      refine ⟨r,⟨l,fun i q => Nat.lt_succ_of_lt (c i q),?_⟩,stays h (B.early r u t e)⟩
      intro i o v
      rcases Nat.eq_or_lt_of_le o with rfl|q
      · exact e
      exact Nat.le_trans e (Nat.le_of_lt (B.ordered q v))
    have b : r = k := by omega
    subst r
    exact ⟨k,⟨l,fun i q => Nat.lt_succ_of_lt (c i q),by intros;omega⟩,stays h (B.bound t a)⟩

theorem complete (B : Basis k m) : Visits (applyBits B.col m) m k := by
  obtain ⟨r,⟨l,_,t⟩,p⟩ := visit B m (Nat.le_refl m)
  rcases Nat.eq_or_lt_of_le l with rfl|a
  · exact p
  exact False.elim (Nat.not_lt_of_ge (t _ (Nat.le_refl r) a) (B.fits r a))

theorem rigid {f : Rate} (h : Visits f m k) :
    ∃ q : Partition, q.cut (2^k) = 2^m ∧ Agree (2^m) q.name f := by
  let u := fun i => if i < 2^m then f i else 2^k+(i-2^m)
  let v := fun j => if p : j < 2^k then choose (h.first j p) else 2^m+(j-2^k)
  have hit (i) : u (v i) = i := by
    by_cases p : i < 2^k
    · obtain ⟨z,y,_⟩ := choose_spec (h.first i p)
      unfold u v
      rw [dite_eq_left p,ite_eq_left z,y]
    unfold u v
    rw [dite_eq_right p,ite_eq_right (by omega)];omega
  have before (i j) (b : i < v j) : u i < j := by
    by_cases p : j < 2^k
    · obtain ⟨z,_,d⟩ := choose_spec (h.first j p)
      unfold v at b
      rw [dite_eq_left p] at b
      unfold u
      rw [ite_eq_left (by omega)]
      exact d i b
    unfold v at b
    rw [dite_eq_right p] at b
    unfold u
    split
    · exact Nat.lt_of_lt_of_le (h.bound _ ‹_›) (by omega)
    omega
  refine ⟨⟨u,v,hit,before⟩,?_,fun i l => ite_eq_left l⟩
  change v (2^k) = _
  simp [v]

end Binary

end
end TreeColors
