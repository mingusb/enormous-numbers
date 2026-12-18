import CanopyPorts

namespace Canopy
open Classical
noncomputable section

theorem lowerSquare {i j k l} (a : i+j < k+l) : pack i j < pack k l := by
  have e := Nat.mul_le_mul a a
  have b : (i+j+1)*(i+j+1) ≤ (k+l)*(k+l) := e
  rw [Nat.mul_succ,Nat.succ_mul] at b
  unfold pack
  omega

theorem unpack {i j k l} : pack i j = pack k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have l₁ := Nat.le_of_not_gt (fun v => (Nat.ne_of_lt (lowerSquare v)) h)
    have l₂ := Nat.le_of_not_gt (fun v => (Nat.ne_of_lt (lowerSquare v)) h.symm)
    have g := Nat.le_antisymm l₂ l₁
    unfold pack at h
    rw [g] at h
    omega
  rintro ⟨rfl,rfl⟩
  rfl

theorem port_unique {p q : Net} (h : port p = port q) : p = q := by
  induction p generalizing q <;> cases q <;> simp [port,unpack] at h ⊢ <;> grind

theorem plugged (q : Net) : plug (port q) = q := by
  have e : ∃ r, port r = port q := ⟨q,rfl⟩
  unfold plug
  rw [dite_eq_left e]
  exact port_unique (choose_spec e)

end
end Canopy
