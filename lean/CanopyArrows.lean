import CanopyRecurrence
import ColorScale

/-! The network asks for a whole table. A solution exists, and
all solutions agree at every encoded position, including the target.
This proves its meaning for arbitrary oracle values. -/

namespace Canopy.Witness
open TreeColors Classical
noncomputable section

def unpair (n : Nat) : Nat × Nat := epsilon fun z => pack z.1 z.2 = n

theorem inverse (i j) : unpair (pack i j) = (i,j) := by
  have h : ∃ z : Nat × Nat, pack z.1 z.2 = pack i j := ⟨(i,j),rfl⟩
  have a := unpack.mp (epsilon_spec h)
  exact Prod.ext a.1 a.2

def diagram (a n : Nat) := arrows a (unpair n).1 (unpair n).2

theorem atCell (a i j) : diagram a (pack i j) = arrows a i j := by
  rw [diagram,inverse]

theorem possible (a : Nat) : recurrence a (diagram a) := by
  unfold recurrence
  simp only [atCell]
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem forced {f a} (h : recurrence a f) (i j) :
    f (pack i j) = arrows a i j := by
  induction i generalizing j with
  | zero => exact h.1 j
  | succ i ih =>
    induction j with
    | zero => exact h.2.1 i
    | succ j u =>
      rw [h.2.2 i j,u,ih]
      rfl

def K (n : Nat) := arrows n n n

theorem knuth (u : Scale) : computes u giant (fun n => K (u n)) := by
  intro n i
  rw [giantRead]
  exact ⟨fun ⟨_,a,d⟩ => d.symm.trans (forced a _ _),
    fun e => ⟨_,possible _,(atCell _ _ _).trans e.symm⟩⟩

end
end Canopy.Witness
