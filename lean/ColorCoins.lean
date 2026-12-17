import ColorCorridor

namespace TreeColors
noncomputable section
namespace Coins
open Desk

def ways (a b r t : Nat) :=
  ∃ X : Rate, (∀ i, i ≤ r → ∃ y, a*X i + b*y = t) ∧
    ∀ i j, i ≤ r → j ≤ r → X i = X j → i=j

def request (f n a b r) :=
  2 ≤ a ∧ 2 ≤ b ∧ Nat.Coprime a b ∧
  Spectrum f n a ∧ Spectrum f n b ∧ Spectrum f n r

def complete (f n k) := ∀ a b r, request f n a b r → ∀ t, k ≤ t → ways a b r t
def threshold (f n) := minimum (complete f n)

def cutoff (a b r : Nat) := (a-1)*(b-1) + (a*b)*r

variable {a b r t : Nat}

theorem product (p : 2 ≤ a) (q : 2 ≤ b) (r) :
    cutoff a b r + a + b = (a*b)*(r+1) + 1 := by
  unfold cutoff
  have h := Nat.mul_le_mul_left a (by omega : 1 ≤ b)
  have j := Nat.mul_le_mul_right (b-1) (by omega : 1 ≤ a)
  rw [Nat.mul_one] at h
  rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at j
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_succ]
  omega

theorem simple (p : 2 ≤ a) (q : 2 ≤ b) (h : Nat.Coprime a b)
    (m : (a-1)*(b-1) ≤ t) : ∃ x y, a*x+b*y=t := by
  obtain ⟨j,e⟩ := Register.translate h (by omega) 0 t
  rw [Nat.zero_add] at e
  let x := j%b
  have l : x < b := Nat.mod_lt _ (by omega)
  have u : (a*x)%b=t%b := (Nat.mul_mod_mod ..).trans e
  have w : a*x ≤ t := by
    apply Nat.le_of_not_gt
    intro g
    have d := Nat.le_of_dvd (by omega : 0 < a*x-t) (Clocks.cancel u.symm)
    have k := Nat.mul_le_mul_left a (by omega : x ≤ b-1)
    have j' := product p q 0
    rw [Nat.mul_sub,Nat.mul_one] at k
    simp only [cutoff,Nat.mul_zero,Nat.add_zero] at j'
    omega
  obtain ⟨y,j'⟩ := Clocks.cancel u
  exact ⟨x,y,by omega⟩

theorem enough (p : 2 ≤ a) (q : 2 ≤ b) (h : Nat.Coprime a b)
    (m : cutoff a b r ≤ t) : ways a b r t := by
  unfold cutoff at m
  obtain ⟨x,y,w⟩ := simple p q h (by omega : (a-1)*(b-1) ≤ t-a*b*r)
  refine ⟨fun i => x+b*i,?_,?_⟩
  · intro i l
    refine ⟨y+a*(r-i),?_⟩
    simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm b a]
    have z : a*b*i+a*b*(r-i)=a*b*r := by rw [← Nat.mul_add,Nat.add_sub_of_le l]
    omega
  intro i j _ _ e
  exact Nat.mul_left_cancel (by omega : 0 < b) (Nat.add_left_cancel e)

theorem short (p : 2 ≤ a) (q : 2 ≤ b) (h : Nat.Coprime a b) (r) :
    ¬ways a b r (cutoff a b r - 1) := by
  rintro ⟨X,z,w⟩
  have pp := Nat.mul_pos (by omega : 0 < a-1) (by omega : 0 < b-1)
  have v : 0 < cutoff a b r := by unfold cutoff;omega
  have sol (i) (l : i < r+1) :
      ∃ j, j < r ∧ X i + 1 = b*(j+1) := by
    obtain ⟨y,eq⟩ := z i (by omega)
    have g := product p q r
    have e : a*(X i+1)+b*(y+1) = a*b*(r+1) := by
      rw [Nat.mul_succ,Nat.mul_succ];omega
    have d : b ∣ a*(X i+1) := by
      have c : b ∣ a*b*(r+1) := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left ..) _
      rw [← e] at c
      exact (Nat.dvd_add_left (Nat.dvd_mul_right b (y+1))).mp c
    obtain ⟨j,vj⟩ := h.symm.dvd_of_dvd_mul_left d
    have tj : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < b*j)
    have u : b*j < b*(r+1) := by
      have t : 0 < b*(y+1) := Nat.mul_pos (by omega) (Nat.succ_pos y)
      apply Nat.lt_of_mul_lt_mul_left (a:=a)
      rw [← vj,← Nat.mul_assoc a b,← e]
      exact Nat.lt_add_of_pos_right t
    have l := Nat.lt_of_mul_lt_mul_left u
    exact ⟨j-1,by omega,by rw [Nat.sub_add_cancel tj];exact vj⟩
  have cap : r+1 ≤ r := by
    refine Incidence.capacity (x:=fun i => X i + 1) (y:=fun j => b*(j+1)) sol ?_
    intro i j l u e
    exact w i j (by omega) (by omega) (Nat.succ.inj e)
  omega

theorem exactTest {f n k} :
    complete f n k ↔ ∀ a b r, request f n a b r → cutoff a b r ≤ k := by
  constructor
  · intro g a b r e
    exact Nat.le_of_not_gt (fun u => short e.1 e.2.1 e.2.2.1 r (g a b r e _ (by omega)))
  intro e a b r u t v
  exact enough u.1 u.2.1 u.2.2.1 (Nat.le_trans (e a b r u) v)

theorem optimal (f n) :
    complete f n (threshold f n) ∧ ∀ k, complete f n k → threshold f n ≤ k := by
  obtain ⟨m,h⟩ := Desk.bounded f n
  apply minimumSpec
  refine ⟨m*m+m*m*m,exactTest.mpr ?_⟩
  rintro a b r ⟨_,_,_,u,v,w⟩
  have l := h _ u
  have g := h _ v
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
    (Nat.mul_le_mul (Nat.mul_le_mul l g) (h _ w))

theorem strict : Summit.Lift threshold := by
  intro f n h p v e s
  have u : Spectrum f n 2 :=
    ⟨.seq (.seq .reset .inc) .inc,by simp [depth];omega,
      .seq (.seq .reset .inc) .inc⟩
  have b : Spectrum f n 3 :=
    ⟨.seq (.seq (.seq .reset .inc) .inc) .inc,
      by simp [depth];omega,.seq (.seq (.seq .reset .inc) .inc) .inc⟩
  have z := exactTest.mp (optimal f n).1 2 3 v
    ⟨by decide,by decide,by decide,u,b,⟨p,by omega,s⟩⟩
  change 2 + 6*v ≤ _ at z
  omega

end Coins

end
end TreeColors
