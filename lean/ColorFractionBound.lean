import ColorFactors

namespace TreeColors
noncomputable section
namespace Ratio

def limit (n) := (slots n)^(slots n+2)

theorem factLe {k m : Nat} (l : k ≤ m) : fact k ≤ m^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [fact,Nat.pow_succ'];exact Nat.mul_le_mul l (ih (by omega))

theorem bound {i n} (l : i < slots n) : reg n i ≤ limit n := by
  have p : 2 ≤ slots n := by unfold slots;omega
  have e : fact (slots n) * (i+1) ≤ slots n ^ (slots n+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (factLe (Nat.le_refl _)) l
  have q := Nat.pow_pos (by omega : 0 < slots n) (n:=slots n+1)
  have t := Nat.mul_le_mul_left (slots n ^ (slots n+1)) p
  unfold reg limit;rw [Nat.pow_succ];omega

theorem space {n k} (l : k ≤ n+3) : limit n ^ k ≤ cap n := by
  unfold limit cap
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by unfold slots;omega : 0 < slots n)
  have a := Nat.mul_le_mul_right k (show slots n + 2 ≤ 2 * slots n by unfold slots;omega)
  have b := Nat.mul_le_mul_left (slots n) (show 2*k ≤ slots n by unfold slots;omega)
  rw [Nat.mul_comm 2 (slots n),Nat.mul_assoc] at a
  rw [Nat.pow_two]
  exact Nat.le_trans a b

def Fits (n k x : Nat) := 0 < x ∧ x ≤ limit n ^ k

theorem Fits.mul {n i j x y} (p : Fits n i x) (q : Fits n j y) :
    Fits n (i+j) (x*y) :=
  ⟨Nat.mul_pos p.1 q.1,by rw [Nat.pow_add];exact Nat.mul_le_mul p.2 q.2⟩

theorem Fits.small {n i x} (p : Fits n i x) (l : i ≤ n+3) : Small n x :=
  ⟨p.1,Nat.le_trans p.2 (space l)⟩

theorem unit {n i} (l : i < slots n) : Fits n 1 (reg n i) :=
  ⟨Nat.lt_trans Nat.zero_lt_one (big n i),by rw [Nat.pow_one];exact bound l⟩

theorem budget (n) : Budget n (input n) (engine n) := by
  have a : Fits n 1 (A n) := unit (by unfold slots;omega)
  have b : Fits n 1 (B n) := unit (by unfold slots;omega)
  have t (i : Nat) (p : i ≤ n) : Fits n 1 (ticket n i) := unit (by unfold slots;omega)
  have h (i : Nat) (p : i < n) : Fits n 1 (hot n i) := unit (by unfold slots;omega)
  have w (i : Nat) (p : i < n) : Fits n 1 (aux n i) := unit (by unfold slots;omega)
  have init : Fits n n (A n ^ n) :=
    ⟨Nat.pow_pos a.1,Nat.pow_le_pow_left (by simpa using a.2) _⟩
  refine ⟨(init.mul (t n (Nat.le_refl _))).small (by omega),?_,?_⟩
  · simp [engine,reset,endPhase,core,group,slots]; omega
  intro q m
  simp only [engine,reset,endPhase,core,group,List.mem_append,List.mem_map,List.mem_range,
    List.mem_cons] at m
  rcases m with ⟨i,l,rfl⟩|⟨i,l,rfl⟩|⟨i,l,rfl⟩|rfl|rfl|⟨i,l,rfl⟩
  · exact ⟨((b.mul (t i (by omega))).mul (w i l)).small (by omega),
      (a.mul (h i l)).small (by omega)⟩
  · exact ⟨(h i l).small (by omega),(w i l).small (by omega)⟩
  · exact ⟨(t i (by omega)).small (by omega),(h i l).small (by omega)⟩
  · exact ⟨a.small (by omega),b.small (by omega)⟩
  · exact ⟨a.small (by omega),(t 0 (by omega)).small (by omega)⟩
  exact ⟨(h i l).small (by omega),(t (i+1) l).small (by omega)⟩

end Ratio

end
end TreeColors
