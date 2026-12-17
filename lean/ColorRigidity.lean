import ColorPlotkin

namespace TreeColors
noncomputable section
namespace Sensors
open Lot Suite PlotScale

theorem equality {f g : Nat → Nat} (m) (h : ∀ i, i < m → f i ≤ g i) :
    sum (List.range m) f ≤ sum (List.range m) g ∧
    (sum (List.range m) f = sum (List.range m) g → ∀ i, i < m → f i = g i) := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    have e := ih (fun i p => h i (by omega))
    have t := h m (Nat.lt_succ_self m)
    rw [List.range_succ,Wire.join,Wire.join,sumStep,sumStep,
      show sum [] f = 0 by rfl,show sum [] g = 0 by rfl]
    refine ⟨by omega,?_⟩
    intro b i l
    by_cases s : i=m
    · subst i;omega
    exact e.2 (by omega) i (by omega)

theorem bound {m k} (G : Nat → Nat → Nat) (e : ∀ x, x < m → ∀ y, y < m → k ≤ G x y) :
    m*(m*k) ≤ pairs m G ∧
      (m*(m*k) = pairs m G → ∀ x, x < m → ∀ y, y < m → k = G x y) := by
  have u (x) (h : x < m) := equality (f:=fun _ => k) (g:=G x) m (e x h)
  have z := equality (f:=fun _ => sum (List.range m) (fun _ => k))
    (g:=fun x => sum (List.range m) (G x)) m (fun i v => (u _ v).1)
  rw [Wire.const,List.length_range,Wire.const,List.length_range] at z
  refine ⟨z.1,fun h x r => (u x r).2 ?_⟩
  rw [Wire.const,List.length_range]
  exact z.2 h x r

variable {n m : Nat} {L : Panel}

def bill (L : Panel) (x y : Nat) := scores L x y + diag (L.length+1) x y

theorem account (m : Nat) (L) :
    pairs m (bill L) = pairs m (scores L) + m*(L.length+1) := by
  unfold bill
  rw [pairSum,diagonal]

theorem owes (h : reliable n L) :
    ∀ x, x < 2^horizon n → ∀ y, y < 2^horizon n → L.length+1 ≤ bill L x y := by
  intro x a y b
  rw [bill,diag]
  split
  · exact Nat.le_add_left ..
  next u =>
    rw [Nat.add_zero]
    exact Nat.lt_of_not_ge (fun v => u (apart a b (h x y v)))

theorem necessary (h : reliable n L) : 2^horizon n ≤ L.length+1 := by
  let m := 2^horizon n
  have l := (bound _ (owes h)).1
  rw [account] at l
  have u := (budget m L).1
  change m*(m*(L.length+1)) ≤ pairs m (scores L)+m*(L.length+1) at l
  have v : m*m ≤ m*(L.length+1) := by grind
  exact Nat.le_of_mul_le_mul_left v (Nat.pow_pos (by decide))

theorem sharp (n) :
    (∃ L, reliable n L ∧ L.length = size n) ∧ size n+1 = 2^horizon n := by
  obtain ⟨L,h,e⟩ := enough n
  obtain ⟨⟨T,a,t⟩,b⟩ := minimumSpec (P:=fun k => ∃ S, reliable n S ∧ S.length=k)
    ⟨_,_,h,rfl⟩
  have u : size n ≤ L.length := b _ ⟨_,h,rfl⟩
  change T.length = size n at t
  have v := necessary a
  exact ⟨⟨T,a,t⟩,by omega⟩

theorem rigid (h : reliable n L) (e : L.length = size n) :
    let m := 2^horizon n
    (∀ f ∈ L, weight f true m = weight f false m) ∧
      ∀ x, x < m → ∀ y, y < m → x ≠ y → scores L x y = m := by
  let t := 2^horizon n
  have b : L.length+1 = t := by rw [e];exact (sharp _).2
  obtain ⟨l,z⟩ := bound _ (owes h)
  have u := budget t L
  have q : t*(t*(L.length+1)) = pairs t (scores L)+t*(L.length+1) ∧
      pairs t (scores L) = L.length*(t*t) := by
    rw [account] at l
    change t*(t*(L.length+1)) ≤ pairs t (scores L)+t*(L.length+1) at l
    have g := u.1
    have v : t*(t*(L.length+1)) = L.length*(t*t)+t*(L.length+1) := by
      rw [← b];grind
    omega
  refine ⟨u.2 q.2,?_⟩
  intro x a y r ne
  have v := z (q.1.trans (account t L).symm) x a y r
  rw [bill,diag,ite_eq_right ne,Nat.add_zero] at v
  exact v.symm.trans b

theorem huge {n} (h : 64 ≤ n) : 2^(2^repeatOp unit (Machine.best n) n) < size n := by
  have g : n < Machine.best n := Machine.exceed (p:=.zero) (e:=.x)
    (show 1+1 < n by omega) .vx
  have q := Dial.span h
  have v := Intervals.exponential (by omega : 4 ≤ n) g (Machine.best n-1)
  rw [show Machine.best n-1+1 = Machine.best n by omega] at v
  have u := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2^repeatOp unit (Machine.best n) n + 2 ≤ horizon n by omega)
  rw [← (sharp n).2,Nat.pow_add] at u
  have d : 0 < 2^(2^repeatOp unit (Machine.best n) n) := Nat.pow_pos (by decide)
  omega

theorem lower {n} (h : 64 ≤ n) : repeatOp unit (Machine.best n) n < size n :=
  Nat.lt_trans Nat.lt_two_pow_self (Nat.lt_trans Nat.lt_two_pow_self (huge h))

end Sensors

theorem fiftiethLarge : 256 ≤ fiftiethEntry :=
  Nat.le_trans fortyNinthLarge (Nat.le_of_lt fiftiethWins)

namespace PlotScale
theorem fiftyFirstJump : repeatOp unit (Machine.best fiftiethEntry) fiftiethEntry < fiftyFirstEntry :=
  Sensors.lower (Nat.le_trans (by decide) fiftiethLarge)
end PlotScale

theorem fiftyFirstWins : fiftiethEntry < fiftyFirstEntry := by
  have h := fiftiethLarge
  have b : fiftiethEntry < Machine.best fiftiethEntry :=
    Machine.exceed (p:=.zero) (e:=.x) (show 1+1 < fiftiethEntry by omega) .vx
  exact Nat.lt_trans (PlotScale.steps (by omega) (by omega : 0 < Machine.best fiftiethEntry))
    PlotScale.fiftyFirstJump

end
end TreeColors
