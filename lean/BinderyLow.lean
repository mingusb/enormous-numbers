import BinderyDeck

namespace Bindery
open Classical
noncomputable section

universe u
variable {A : Type u} {p q : Energy} {i j : Site} {s : Setting} {f g : A → Spin}

theorem attains (cost : A → Nat) (x : A) :
    (∃ y, cost y = low cost) ∧ ∀ y, low cost ≤ cost y := by
  have best : ∃ n, (∃ y, cost y = n) ∧ ∀ y, n ≤ cost y := by
    suffices h : ∀ k, (∃ y, cost y = k) → ∃ n, (∃ y, cost y = n) ∧ ∀ y, n ≤ cost y from
      h _ ⟨x,rfl⟩
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a
      by_cases h : ∃ y, cost y < k
      · obtain ⟨y,t⟩ := h
        exact ih _ t ⟨y,rfl⟩
      exact ⟨k,a,fun y => Nat.le_of_not_lt fun e => h ⟨y,e⟩⟩
  rw [low,dite_eq_left best]
  exact choose_spec best

theorem lowZero (cost : A → Nat) (x : A) : low cost = 0 ↔ ∃ y, cost y = 0 := by
  obtain ⟨⟨y,a⟩,h⟩ := attains cost x
  constructor
  · exact fun e => ⟨y,a.trans e⟩
  rintro ⟨z,e⟩
  exact Nat.eq_zero_of_le_zero (e ▸ h z)

theorem exactTest (z : A) :
    test f g i j s = 0 ↔ ∃ x, s i = f x ∧ s j = g x := by
  unfold test
  rw [lowZero _ z]
  simp [miss]

theorem exactRelax :
    relax i p s = 0 ↔ ∃ x, p (drift i s x) = 0 :=
  lowZero _ (s i)

@[simp] theorem driftSame {x} : drift i s x i = x := by simp [drift]
theorem driftOther {x} (h : j ≠ i) : drift i s x j = s j := by simp [drift,h]

end
end Bindery
