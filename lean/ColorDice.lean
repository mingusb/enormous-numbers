import ColorOpenPrice

namespace TreeColors
noncomputable section
namespace Dice

abbrev Weights := Nat → Int
def point (j : Nat) := ((2^j : Nat) : Int)
def moment (f : Weights) (j : Nat) : Nat → Int
  | 0 => 0
  | m+1 => moment f j m + f m * (point m)^j
def faces (f : Weights) : Nat → Nat
  | 0 => 0
  | m+1 => faces f m + (f m).natAbs
def equal (d : Nat) (f : Weights) :=
  ∀ j, j ≤ d → moment f j (d+2) = 0
def possible (d k : Nat) :=
  ∃ f, equal d f ∧ 0 < k ∧ faces f (d+2) = 2*k
def least (d) := minimum (possible d)
def cost (n) := least (Suite.horizon n)

end Dice

def sixtyFirstEntry := Dice.cost sixtiethEntry

namespace Dice

theorem twice (f : Weights) (k) :
    (faces f k : Int) + moment f 0 k = 2 * (Lot.sum (List.range k) (fun i => (f i).toNat) : Nat) := by
  induction k with
  | zero => simp [faces,moment,Lot.sum]
  | succ k ih =>
    rw [faces,moment,Int.pow_zero,Int.mul_one,List.range_succ]
    simp only [Lot.sum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at *
    omega

theorem fair {d k f} (h : equal d f) (u : faces f (d+2) = 2*k) :
    Lot.sum (List.range (d+2)) (fun i => (f i).toNat) = k ∧
    Lot.sum (List.range (d+2)) (fun i => (-f i).toNat) = k := by
  have q := twice f (d+2)
  rw [h 0 (Nat.zero_le _),u] at q
  have r (m) : faces f m = Lot.sum (List.range m) (fun i => (f i).toNat) +
      Lot.sum (List.range m) (fun i => (-f i).toNat) := by
    induction m with
    | zero => simp [faces,Lot.sum]
    | succ m ih =>
      rw [faces,List.range_succ]
      simp only [Lot.sum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero] at *
      omega
  have t := r (d+2)
  omega

theorem points (j) : point (j+1) = point j * 2 := by simp [point,Int.pow_succ]

theorem remove (f : Weights) (a : Int) (k j) :
    moment (fun i => (a-point i)*f i) j k = a * moment f j k - moment f (j+1) k := by
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    rw [moment,ih,moment,moment,Int.pow_succ]
    grind

theorem linear (f g : Weights) (a : Int) (k j) :
    moment (fun i => f i - a*g i) j k = moment f j k - a * moment g j k := by
  induction k with
  | zero => simp [moment]
  | succ k ih => rw [moment,ih,moment,moment];grind

theorem nonsingular (m) (f : Weights) (h : ∀ j, j < m → moment f j m = 0) :
    ∀ i, i < m → f i = 0 := by
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    let g : Weights := fun i => (point m - point i)*f i
    have z (j) (a : j < m) : moment g j m = 0 := by
      have x := h j (by omega)
      have y := h (j+1) (by omega)
      unfold g
      rw [remove]
      rw [moment] at x y
      rw [Int.pow_succ] at y
      grind
    have r (i) (l : i < m) : f i = 0 := by
      have q := ih g z i l
      have p : point i < point m := Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) l)
      exact (Int.mul_eq_zero.mp q).resolve_left (by omega)
    have s (j) (a : j ≤ m) : moment f 0 j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [moment,r _ (by omega),ih (by omega)];simp
    intro i a
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with l|l
    · exact r _ l
    subst i
    have q := h 0 (Nat.succ_pos _)
    rw [moment,s _ (Nat.le_refl _),Int.pow_zero,Int.mul_one,Int.zero_add] at q
    exact q

end Dice

end
end TreeColors
