import ColorRevision

namespace TreeColors
noncomputable section
namespace Revision
open Query Machine Scan

def left (k : Nat) (x : Tape) : Rate
  | 0 => k
  | t+1 => left k x t - (x (t+1)).toNat
def track (k : Nat) (x : Tape) (t : Nat) := left k x (t-1)
def mimic (k : Nat) : Policy := fun x t => bit (track k x t)

theorem atStep (k) (x) {t} (p : 0 < t) :
    track k x (t+1) = track k x t - (x t).toNat := by
  cases t with
  | zero => omega
  | succ t => rfl

theorem prefixOK (k) {x y t} (h : Agree t x y) : track k x t = track k y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases a : t = 0
    · subst t;rfl
    rw [atStep k x (by omega),atStep k y (by omega),h t (by omega),
      ih (fun i p => h i (by omega))]

theorem economical (k) (x t) : flips (mimic k x) t + track k x t ≤ k := by
  induction t with
  | zero => simp [flips,track,left]
  | succ t ih =>
    rw [flips]
    by_cases g : 0 < t
    · have s := atStep k x g
      split
      · omega
      rename_i e
      have v : track k x (t+1) ≠ track k x t :=
        fun v => e (congrArg bit v.symm)
      omega
    rw [Nat.eq_zero_of_not_pos g]
    simp [flips,mimic,track,left]

def right (k : Nat) (p : Policy) :=
  ∀ x, ∃ i, ∀ t, i ≤ t → p x t = bit (track k x t)
def quiet (x : Tape) (i : Nat) := ∀ t, i ≤ t → x t = false

theorem holds (k) {x i} (a : 0 < i) (z : quiet x i) {t} (h : i ≤ t) :
    track k x t = track k x i := by
  induction h with
  | refl => rfl
  | @step t u ih =>
    rw [atStep k x (t:=t) (Nat.lt_of_lt_of_le a u),z _ u,ih]
    rfl

theorem matching {p : Policy} (c : causal p) {x y : Tape} {i} (h : Agree i x y) :
    flips (p x) i = flips (p y) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have l : Agree i x y := fun j e => h j (by omega)
    rw [flips,flips,ih l,c _ _ _ l,c _ _ _ h]

theorem toggle (r) : bit (r+1) ≠ bit r := by simp [bit];omega

theorem force {p : Policy} {k} (c : causal p) (h : right k p) (r)
    {x : Tape} {t} (a : 0 < t) (e : track k x t = r) (g : p x t = bit r) :
    ∃ y v, flips (p x) t + r ≤ flips (p y) v := by
  induction r generalizing x t with
  | zero => exact ⟨x,t,Nat.le_refl _⟩
  | succ r ih =>
    let y : Tape := fun j => if j < t then x j else decide (j = t)
    have same : Agree t x y := fun j l => (ite_eq_left l).symm
    have z : quiet y (t+1) := by
      intro j b
      simp [y,show ¬j<t by omega,show j ≠ t by omega]
    have q : track k y (t+1) = r := by
      rw [atStep _ _ a,← prefixOK k same,e,show y t = true by simp [y]]
      rfl
    obtain ⟨i,u⟩ := h y
    let s := t+1+i
    have b : track k y s = r := (holds k (by omega) z (by unfold s;omega)).trans q
    have j : p y s = bit r := (u s (by unfold s;omega)).trans (congrArg bit b)
    have v : p y t ≠ p y s := by rw [← c _ _ _ same,g,j];exact toggle _
    have m := charge (p y) (show t ≤ s by unfold s;omega) v
    obtain ⟨w,l,f⟩ := ih (by unfold s;omega) b j
    exact ⟨w,l,by rw [matching c same];omega⟩

theorem necessary {p : Policy} {k} (c : causal p) (h : right k p) : ∃ y v, k ≤ flips (p y) v := by
  obtain ⟨i,u⟩ := h Blank
  have q : track k Blank (i+1) = k := holds k (i:=1) (by decide) (fun _ _ => rfl) (by omega)
  obtain ⟨y,v,b⟩ := force c h k (by omega) q ((u _ (by omega)).trans (congrArg bit q))
  exact ⟨y,v,by omega⟩

end Revision

end
end TreeColors
