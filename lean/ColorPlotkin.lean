import ColorSensors

namespace TreeColors
noncomputable section
namespace Sensors
open Lot Suite

def pairs (m : Nat) (f : Nat → Nat → Nat) :=
  sum (List.range m) (fun i => sum (List.range m) (f i))

def weight (f : Test) (b : Bool) (m : Nat) :=
  sum (List.range m) (fun i => if f i = b then 1 else 0)

def scores (L : Panel) := fun x y => 2*distance L x y

theorem binary (m) (f : Test) : weight f true m + weight f false m = m := by
  rw [weight,weight,← sumAdd]
  have v : (fun i => (if f i = true then 1 else 0) + (if f i = false then 1 else 0)) =
      fun _ => (1:Nat) := by
    funext i;cases f i <;> rfl
  simp only [v,Wire.const,List.length_range,Nat.mul_one]

theorem products (m) (f : Test) :
    pairs m (scores [f]) = 4*(weight f true m)*(weight f false m) := by
  let r := List.range m
  have u (i) :
      sum r (scores [f] i) =
      (if f i = true then 1 else 0) * (weight f false m * 2) +
      (if f i = false then 1 else 0) * (weight f true m * 2) := by
    cases e : f i with
    | true =>
      simp only [ite_true,Bool.true_eq_false,ite_false,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
      rw [weight,← sumMul]
      apply congrArg (sum r)
      funext j
      simp [scores,distance,tally,Lot.sum,e]
      cases f j <;> simp
    | false =>
      simp only [ite_true,Bool.false_eq_true,ite_false,Nat.one_mul,Nat.zero_mul,Nat.zero_add]
      rw [weight,← sumMul]
      apply congrArg (sum r)
      funext j
      simp [scores,distance,tally,Lot.sum,e]
      cases f j <;> simp
  change sum r (fun i => sum r (scores [f] i)) = _
  rw [show (fun i => sum r (scores [f] i)) =
    (fun i => (if f i = true then 1 else 0) * (weight f false m * 2) +
    (if f i = false then 1 else 0) * (weight f true m * 2)) by funext;apply u]
  rw [sumAdd,sumMul,sumMul]
  change weight f true m * (weight f false m * 2) +
    weight f false m * (weight f true m * 2) = _
  grind

theorem pairSum (m) (f g : Nat → Nat → Nat) :
    pairs m (fun x y => f x y + g x y) = pairs m f + pairs m g := by
  simp only [pairs,sumAdd]

theorem line (m) (f : Test) :
    pairs m (scores [f]) ≤ m*m ∧
      (pairs m (scores [f]) = m*m → weight f true m = weight f false m) := by
  rw [products]
  have g := binary m f
  generalize weight f true m = x at g ⊢
  generalize weight f false m = y at g ⊢
  rcases Nat.le_total x y with h|h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    subst m
    have s : r=0 ∨ 0 < r*r := by
      by_cases v : r=0
      · exact .inl v
      exact .inr (Nat.mul_pos (by omega) (by omega))
    grind
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  subst m
  have s : r=0 ∨ 0 < r*r := by
    by_cases v : r=0
    · exact .inl v
    exact .inr (Nat.mul_pos (by omega) (by omega))
  grind

theorem budget (m) (L : Panel) :
    pairs m (scores L) ≤ L.length*(m*m) ∧ (pairs m (scores L) = L.length*(m*m) →
      ∀ f ∈ L, weight f true m = weight f false m) := by
  induction L with
  | nil =>
    have t (i) : scores [] i = fun _ => 0 := by
      funext; simp [scores,distance,tally,sum]
    simp [pairs,t,Wire.const]
  | cons f L ih =>
    have e : scores (f::L) = fun x y => scores [f] x y + scores L x y := by
      funext x y
      simp [scores,distance,tally,sum,Nat.mul_add]
    rw [e,pairSum,List.length_cons,Nat.succ_mul]
    have t := line m f
    refine ⟨by omega,?_⟩
    intro z r h
    rcases List.mem_cons.mp h with rfl|h
    · exact t.2 (by omega)
    exact ih.2 (by omega) _ h

def diag (k x y : Nat) := if x = y then k else 0

theorem face {x m} (e : x < m) (k) : sum (List.range m) (diag k x) = k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,Wire.join,sumStep]
    by_cases t : x < m
    · rw [ih t,diag,ite_eq_right (Nat.ne_of_lt t)]
      simp [sum]
    have z : sum (List.range m) (diag k x) = 0 := by
      have v : (List.range m).map (diag k x) = (List.range m).map (fun _ => 0) := by
        apply List.map_inj_left.mpr
        intro i h
        rw [diag,ite_eq_right (by have := List.mem_range.mp h;omega)]
      change ((List.range m).map (diag k x)).sum = _
      rw [v]
      exact (Wire.const _ 0).trans (Nat.mul_zero _)
    rw [z,diag,ite_eq_left (by omega)]
    simp [sum]

theorem diagonal (m k) : pairs m (diag k) = m*k := by
  have v : (List.range m).map (fun x => sum (List.range m) (diag k x)) =
      (List.range m).map (fun _ => k) :=
    List.map_inj_left.mpr (fun _ e => face (List.mem_range.mp e) _)
  unfold pairs
  exact (congrArg List.sum v).trans ((Wire.const _ _).trans (by simp))

end Sensors

end
end TreeColors
