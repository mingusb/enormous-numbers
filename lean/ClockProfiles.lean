import ClockPages

namespace ReturnLaw.Transfer
open Classical Dovetail.Code Clock Clock.Chart
noncomputable section

/-! Vary both occurrences of the resource parameter in the allocation.
The machine schedule and stopping condition are unchanged. -/
def catalogue (b : Nat) := Dovetail.words (operations (pools b)) (2^b)
def budget (b : Nat) := allocation (catalogue b)
def rerun (b : Nat) := Dovetail.record (budget b)
def layers (b : Nat) := (b+128)*2^b

attribute [local irreducible] width alphabet pools depth pages

theorem samePages : catalogue level = pages := by
  rw [catalogue, ← alphabetDef, ← depthDef, ← pagesDef]

theorem sameRun : rerun level = TreeColors.hundredSixthEntry := by
  rw [rerun, budget, samePages, ← minusDef]
  exact rfl

theorem fitBook (b : Nat) : (catalogue b).length ≤ allowance (2^b) :=
  boundAt b _ _ rfl rfl (Nat.pow_pos (by decide)) _ rfl

theorem clockable (b : Nat) {l} (hl : l ∈ catalogue b) :
    Known.{16,1} palette (request l) (layers b) := by
  unfold catalogue at hl
  obtain ⟨e,g⟩ := Dovetail.memWords.mp hl
  have good : Checked b l := fun o ho => safeAt b b (by omega) o (g o ho)
  rw [layers, ← e]
  exact translateAt good

theorem anyWidth (b : Nat) :
    ∃ k : Nat, Known.{16,1} palette k (layers b) ∧
      budget b ≤ 1 + allowance (2^b) * k := by
  obtain ⟨k,p,g⟩ := envelope (xs:=catalogue b) (d:=layers b) fun _ h => clockable b h
  rw [budget, eqAux]
  exact ⟨k,p,Nat.add_le_add_left (Nat.le_trans g (Nat.mul_le_mul_right k (fitBook b))) 1⟩

end
end ReturnLaw.Transfer
