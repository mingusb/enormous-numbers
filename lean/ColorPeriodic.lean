import ColorWave

namespace TreeColors
noncomputable section
namespace Wave

def square (L : Nat) : Seq := fun i => if i % (L+L) < L then 1 else -1

theorem period (L i : Nat) : square L (i+(L+L)) = square L i := by
  simp [square]

theorem half {L} (p : 0 < L) (i : Nat) : square L (i+L) = -square L i := by
  have t := Nat.mod_lt i (by omega : 0 < L+L)
  unfold square
  rw [← Nat.mod_add_mod]
  by_cases h : i % (L+L) < L
  · rw [Nat.mod_eq_of_lt (by omega : i % (L+L)+L < L+L),
      ite_eq_right (by omega),ite_eq_left h]
  rw [show i%(L+L)+L = i%(L+L)-L+(L+L) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i%(L+L)-L < L+L),
      ite_eq_left (by omega),ite_eq_right h]
  rfl

theorem negRaw {L} (p : 0 < L) (i r) : raw (square L) (i+L) r = -raw (square L) i r := by
  induction r with
  | zero => rfl
  | succ j ih =>
    unfold raw at *
    rw [sum,sum,ih,Nat.add_right_comm i L,half p]
    omega

theorem gone {L} (p : 0 < L) : energy (square L) (L+L) (2*L) = 0 := by
  have h (i) : raw (square L) i (2*L) = 0 := by rw [pair,negRaw p];omega
  simp [energy,h,constant]

theorem plate {L i r : Nat} (u : i+r ≤ L) : raw (square L) i r = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    specialize ih (by omega)
    unfold raw at *
    rw [sum,ih,square,Nat.mod_eq_of_lt (by omega : i+r < L+L),
      ite_eq_left (by omega),Int.natCast_succ]

theorem slope {L i r : Nat} (a : i ≤ L) (p : r ≤ L) (b : L ≤ i+r) :
    raw (square L) i r = 2*((L:Int)-i)-r := by
  induction r with
  | zero =>
    have := Nat.le_antisymm a (by omega)
    simp [this,raw,sum]
  | succ r ih =>
    by_cases g : L ≤ i+r
    · specialize ih (by omega) g
      unfold raw at *
      rw [sum,ih,square,Nat.mod_eq_of_lt (by omega : i+r < L+L),ite_eq_right (by omega)]
      omega
    rw [plate (by omega)]
    omega

theorem squares (n : Nat) (r : Int) :
    3*sum (fun j => (r-2*(j:Int))^2) n =
    3*n*r^2 - 6*r*n*(n-1: Int) + 2*n*(n-1:Int)*(2*n-1:Int) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,Int.natCast_succ];grind

theorem spectrum {L r} (p : 0 < L) (h : r ≤ L) :
    3*energy (square L) (L+L) r = 6*(L:Int)*r^2 - 4*((r:Int)^3-r) := by
  let f i := raw (square L) i r ^ 2
  have q : (fun j => f (L+j)) = f := by
    funext j
    simp only [f,Nat.add_comm L j,negRaw p]
    grind
  have a : sum f (L-r) = ((L:Int)-r)*r^2 := by
    rw [← Int.ofNat_sub h,← constant]
    apply congr
    intro i b
    unfold f
    rw [plate (by omega)]
  have b : sum (fun i => f (L-r+i)) r = sum (fun i => ((r:Int)-2*i)^2) r := by
    apply congr
    intro i t
    unfold f
    rw [slope (by omega) h (by omega)]
    congr 1
    omega
  have k := split f (L-r) r
  rw [Nat.sub_add_cancel h,a,b] at k
  change 3*sum f (L+L) = _
  rw [split,q,k]
  have y := squares r r
  grind

theorem squareOff {d j : Nat} (h : d < j) :
    energy (square (2^d)) (2^d+2^d) (2^j) = 0 := by
  induction h with
  | refl => rw [Nat.pow_succ,Nat.mul_comm];exact gone (Nat.pow_pos (by decide))
  | @step j _ ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^j)]
    have s := decreases (period (2^d)) (2^j)
    have b : 0 ≤ energy (square (2^d)) (2^d+2^d) (2*2^j) := by
      have t := nonneg (mix.one (m:=j) (p:=2^d+2^d) (f:=square (2^d))
        (by have := Nat.lt_two_pow_self (n:=d);omega) (period _)) (j+1)
      simpa [meter,Nat.pow_succ,Nat.mul_comm] using t
    omega

end Wave

end
end TreeColors
