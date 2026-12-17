import RooksCoupled

namespace Rooks
open Classical
noncomputable section


open Harmonics (Jack Box port Link)
open Harmonics.Jack
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {n : Nat} {l : List Box} {f g b : Box}

theorem together (u : works f n) (v : works g n)
    (h : b ∈ Harmonics.serial f g ++ Harmonics.fork f g) : works b (n+128) := by
  rcases f with ⟨a,c,f⟩
  rcases g with ⟨j,k,g⟩
  rcases List.mem_append.mp h with h|h
  · unfold Harmonics.serial at h
    dsimp only at h
    split at h
    · next d =>
        subst j
        simp at h
        subst b
        exact serialOK u v
    simp at h
  unfold Harmonics.fork at h
  dsimp only at h
  split at h
  · next d =>
      subst j
      simp at h
      subst b
      exact forkOK u v
  simp at h

theorem opened (u : works f n) (h : b ∈ Harmonics.socket f) : works b (n+128) := by
  rcases f with ⟨a,c,f⟩
  cases a <;> simp [Harmonics.socket] at h
  subst b
  exact socketOK u

theorem looped (u : works f n) (h : b ∈ Harmonics.feedback f) : works b (n+128) := by
  rcases f with ⟨a,c,f⟩
  cases a <;> try exact absurd h (List.not_mem_nil)
  cases c <;> try exact absurd h (List.not_mem_nil)
  rw [Harmonics.feedback] at h
  split at h
  · next d =>
      simp at h
      subst b
      exact feedbackOK u d
  simp at h

theorem step (u : ∀ i ∈ l, works i n) (h : b ∈ Harmonics.wire l) : works b (n+128) := by
  unfold Harmonics.wire at h
  simp only [List.mem_append,List.mem_flatMap] at h
  rcases h with ((w|w)|(⟨f,v,t⟩|⟨f,v,t⟩))|⟨f,v,g,d,t⟩
  · exact (u b w).later (Nat.le_add_right _ _)
  · apply commonOK _ w
    intro a m
    obtain ⟨g,wg,r⟩ := List.mem_flatMap.mp m
    simp at r
    rcases r with rfl|rfl
    · exact (u g wg).src
    exact (u g wg).dst
  · exact opened (u f v) t
  · exact looped (u f v) t
  exact together (u f v) (u g d) (List.mem_append.mpr t)

theorem allBoxes (n) : ∀ b ∈ Harmonics.rack n, works b (256 + 128*n) := by
  induction n with
  | zero =>
    intro b u
    rw [Nat.mul_zero,Nat.add_zero]
    rcases List.mem_append.mp u with h|h
    · exact starting h
    apply commonOK (n:=128) _ h
    intro i h
    simp [Harmonics.bases] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact fun b m => step ih m

end
end Rooks
