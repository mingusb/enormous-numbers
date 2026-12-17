import ColorCapital

namespace TreeColors
open Classical
noncomputable section
namespace Capital

def spent : List Nat → Nat → Nat
  | [],_ => 0
  | i::l,t => (if i<t then 1 else 0) + spent l t

theorem card (l t) : spent l t ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih => rw [spent,List.length_cons];split <;> omega

theorem bought (l t) :
    spent l t ≤ spent l (t+1) ∧ (t ∈ l → spent l t < spent l (t+1)) := by
  induction l with
  | nil => simp [spent]
  | cons i l ih =>
    rw [spent,spent,List.mem_cons]
    grind

def stake (l : List Nat) (m : Nat) : Account
  | [] => m
  | x::h => let u := stake l m h
            if h.length ∈ l ∧ 0 < u ∧ u < 2*m then
              (if x then u+1 else u-1)
            else u

theorem bounded (l m h) : stake l m h ≤ 2*m := by
  induction h with
  | nil => simp [stake];omega
  | cons x h ih =>
    rw [stake]
    grind

theorem play (l m) : fair m (stake l m) := by
  refine ⟨rfl,fun h => ⟨bounded _ _ _,?_⟩⟩
  rw [stake,stake]
  grind

theorem edgeCost (l m h) :
    energy (stake l m) (false::h) + energy (stake l m) (true::h) +
    2*spent l h.length ≤ 2*(energy (stake l m) h + spent l (h.length+1)) := by
  have u := bought l h.length
  unfold energy
  rw [stake,stake]
  by_cases a : h.length ∈ l ∧ 0 < stake l m h ∧ stake l m h < 2*m
  · have b := u.2 a.1
    have t : stake l m h = stake l m h - 1 + 1 := by omega
    rw [ite_eq_left a,ite_eq_left a]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    generalize stake l m h - 1 = x at t ⊢
    rw [t]
    grind
  rw [ite_eq_right a,ite_eq_right a]
  omega

theorem burn (l m k h) :
    total (energy (stake l m)) k h + 2^k*spent l h.length ≤
    2^k*(energy (stake l m) h + spent l (h.length+k)) := by
  induction k generalizing h with
  | zero => simp [total]
  | succ k ih =>
    have a := ih (false::h)
    have b := ih (true::h)
    have c := Nat.mul_le_mul_left (2^k) (edgeCost l m h)
    simp only [List.length_cons,Nat.succ_add] at a b
    rw [total,Nat.pow_succ]
    dsimp only
    grind

theorem alive (l : List Nat) (m k) (h : History) (i) (t : i ∈ l)
    (a : h.length ≤ i) (b : i < h.length+k)
    (r : 0 < stake l m h) (u : stake l m h < 2*m) :
    noisy (stake l m) k h = 2^k := by
  induction k generalizing h with
  | zero => omega
  | succ k ih =>
    rw [noisy]
    dsimp only
    split
    next g =>
      have p : h.length ≠ i := by
        intro v
        have f := g.2
        rw [stake,ite_eq_left (And.intro (v.symm ▸ t) (And.intro r u))] at f
        simp at f
      rw [ih (false::h) (by simp;omega) (by simp;omega) (by rwa [g.1]) (by rwa [g.1]),
        ih (true::h) (by simp;omega) (by simp;omega) (by rwa [g.2]) (by rwa [g.2]),
        Nat.pow_succ,Nat.mul_two]
    rfl

theorem square (m v : Nat) : 2*m*v ≤ v*v + m*m := by
  rcases Nat.le_total m v with h|h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  grind

theorem massBound (l : List Nat) (m k d) (h : History) (i) (t : i ∈ l)
    (a : h.length+d ≤ i) (b : i < h.length+d+k) :
    let w := stake l m
    2^k * (2*m * total w d h) ≤
      2^k * total (energy w) d h + m*m * total (noisy w k) d h := by
  induction d generalizing h with
  | zero =>
    simp only [total,energy]
    by_cases v : 0 < stake l m h ∧ stake l m h < 2*m
    · rw [alive l m k h i t a b v.1 v.2]
      have y := Nat.mul_le_mul_left (2^k) (square m (stake l m h))
      grind
    have e := bounded l m h
    have q : stake l m h = 0 ∨ stake l m h = 2*m := by omega
    rcases q with q|q <;> rw [q] <;> simp
  | succ d ih =>
    have v := ih (false::h) (by simp;omega) (by simp;omega)
    have u := ih (true::h) (by simp;omega) (by simp;omega)
    simp only [total] at *
    grind

theorem secured (l : List Nat) (m k t i) (r : i ∈ l) (p : t ≤ i) (q : i < t+k)
    (g : 0 < m) (h : 2*spent l t ≤ m*m) : ¬ good (stake l m) t k := by
  have e := massBound l m k t [] i r (by simpa) (by simpa)
  dsimp only at e
  rw [mean (play l m), (play l m).1] at e
  have u := burn l m t []
  simp only [energy,List.length_nil,Nat.zero_add] at u
  have y := Nat.mul_le_mul_left (2^k) u
  have z := Nat.mul_le_mul_left (2^t * 2^k) h
  have x := Nat.mul_le_mul_left (2^t * 2^k) (Nat.zero_le (spent l 0))
  intro w
  unfold good at w
  rw [Nat.pow_add] at w
  have c := Nat.mul_lt_mul_of_pos_left w (Nat.mul_pos g g)
  rw [show stake l m [] = m by rfl] at y
  grind

theorem reserve {i t l} (r : i ∈ l) (f : t ≤ i) : spent l t < l.length := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [spent,List.length_cons]
    have w := card l t
    rcases List.mem_cons.mp r with e|e
    · rw [← e,ite_eq_right (Nat.not_lt_of_ge f)]
      omega
    have v := ih e
    split <;> omega


end Capital

end
end TreeColors
