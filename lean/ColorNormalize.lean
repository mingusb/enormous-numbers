import ColorCalculus

/-! Finite branching turns normalization into a numerical bound. -/
namespace TreeColors
noncomputable section
namespace Calculus
open Ty Code Rewrite
local infixr:30 " ⇒ₜ " => Ty.fn
local infixl:68 " ⬝ " => Code.app

def alphabet := [zero,inc,K,S,iter]
def pool : Nat → List Code
  | 0 => []
  | n+1 => alphabet ++ (pool n).flatMap (fun x => (pool n).map (app x))

theorem positive (f) : 0 < size f := by cases f <;> simp [size]

theorem cover {n f} (h : size f ≤ n) : f ∈ pool n := by
  induction n generalizing f with
  | zero => exact False.elim (Nat.not_le_of_lt (positive f) h)
  | succ n ih =>
    rw [pool]
    cases f with
    | app x y =>
      rw [size] at h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,ih (by omega),
        List.mem_map.mpr ⟨y,ih (by omega),rfl⟩⟩)
    | _ => simp [alphabet]

theorem localBound {x y} (s : Step x y) : size x ≤ 2*size y := by
  induction s <;> simp only [size] <;> omega

theorem finiteMax {A : Type} (l : List A) (P : A → Nat → Prop)
    (h : ∀ x ∈ l, ∃ b, ∀ i, P x i → i ≤ b) :
    ∃ b, ∀ x ∈ l, ∀ i, P x i → i ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨u,m⟩ := h a List.mem_cons_self
    obtain ⟨v,k⟩ := ih (fun x e => h x (List.mem_cons_of_mem _ e))
    refine ⟨u+v,?_⟩
    intro x b i z
    rcases List.mem_cons.mp b with rfl|t
    · exact Nat.le_trans (m i z) (Nat.le_add_right _ _)
    exact Nat.le_trans (k x t i z) (Nat.le_add_left _ _)

theorem bound {x} (h : Acc Step x) : ∃ b, ∀ k y, Path Forward k x y → k ≤ b := by
  induction h with
  | intro x _ ih =>
    let P := fun t k => Step t x ∧ ∃ y, Path Forward k t y
    have a : ∀ t ∈ pool (2*size x), ∃ b, ∀ i, P t i → i ≤ b := by
      intro t _
      by_cases e : Step t x
      · obtain ⟨b,w⟩ := ih _ e
        exact ⟨b,fun i ⟨_,_,p⟩ => w i _ p⟩
      exact ⟨0,fun _ z => False.elim (e z.1)⟩
    obtain ⟨b,g⟩ := finiteMax _ P a
    refine ⟨b+1,?_⟩
    intro k y t
    cases t with
    | stay => exact Nat.zero_le _
    | via e p => exact Nat.succ_le_succ (g _ (cover (localBound e)) _ ⟨e,_,p⟩)

theorem num (n) : Typed (numeral n) nat := by
  induction n with
  | zero => exact .z
  | succ n ih => exact .ap .s ih

theorem attained {n} (h : 1 ≤ n) : Peak (Lasts n) (run n) := by
  let P := fun f k => Typed f (nat ⇒ₜ nat) ∧ ∃ y, Path Forward k (f ⬝ numeral n) y
  have a : ∀ f ∈ pool n, ∃ b, ∀ i, P f i → i ≤ b := by
    intro f _
    by_cases t : Typed f (nat ⇒ₜ nat)
    · obtain ⟨b,v⟩ := bound (strong (t.ap (num n)))
      exact ⟨b,fun i ⟨_,_,p⟩ => v i _ p⟩
    exact ⟨0,fun i z => False.elim (t z.1)⟩
  obtain ⟨b,g⟩ := finiteMax _ P a
  exact hasPeak (b:=b) (fun k ⟨f,y,s,t,p⟩ => g f (cover s) k ⟨t,y,p⟩) ⟨0,inc,_,h,.s,.stay⟩

end Calculus

end
end TreeColors
