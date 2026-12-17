import ParityFinite

namespace Parity
open Classical
noncomputable section

variable {p q : Tensor} {n m : Nat}

theorem pool.same (a : pool n p) (h : ∀ s, p s ↔ q s) : pool n q :=
  (show p = q from funext fun s => propext (h s)) ▸ a

theorem unit (n) : pool n (fun _ => True) := by
  cases n with
  | zero => exact ring.one
  | succ => rw [pool.eq_2]; exact ring.one

theorem pool.times (a : pool n p) (b : pool n q) :
    pool n (fun s => p s ∧ q s) := by
  cases n with
  | zero => exact ring.mul a b
  | succ => rw [pool.eq_2] at *;exact ring.mul a b

theorem pool.neg (a : pool n p) : pool n (fun s => ¬p s) := by
  have t := unit n
  have u : pool n (fun s => p s ≠ True) := by
    cases n with
    | zero => exact ring.add a t
    | succ => rw [pool.eq_2] at *;exact ring.add a t
  exact u.same fun _ => by simp

theorem pool.implies (a : pool n p) (b : pool n q) : pool n (fun s => p s → q s) :=
  (a.times b.neg).neg.same (fun _ => by simp)

theorem pool.image (a : pool n p) (w : List Port) (b) : pool (n+1) (shadow w b p) := by
  rw [pool.eq_2]
  exact ring.atom ⟨w,b,_,a,rfl⟩

theorem pool.keep (a : pool n p) : pool (n+1) p := by
  apply (a.image [] false).same
  intro s
  constructor
  · rintro ⟨t,⟨b,g⟩,u⟩
    have z : s = t := Prod.ext (funext fun i => b i (by simp)) (g rfl)
    exact z.symm ▸ u
  exact fun u => ⟨s,⟨fun _ _ => rfl,fun _ => rfl⟩,u⟩

theorem pool.raise (a : pool n p) (e : n ≤ m) : pool m p := by
  induction e with
  | refl => exact a
  | step _ h => exact h.keep

theorem first (h : elementary p) (n) : pool n p :=
  pool.raise (n:=0) (ring.atom h) (Nat.zero_le n)

theorem allAt {I : Type u} (l : List I) (g : I → Tensor) (a : ∀ i ∈ l, pool n (g i)) :
    pool n (fun s => ∀ i ∈ l, g i s) := by
  induction l with
  | nil => exact (unit n).same fun _ => by simp
  | cons i l ih =>
    have k := a i List.mem_cons_self
    have z := ih (fun j u => a j (List.mem_cons_of_mem _ u))
    exact (k.times z).same (fun _ => by simp)

theorem someAt {I : Type u} (l : List I) (g : I → Tensor) (a : ∀ i ∈ l, pool n (g i)) :
    pool n (fun s => ∃ i ∈ l, g i s) :=
  (allAt l (fun i s => ¬g i s) fun i u => (a i u).neg).neg.same fun _ => by simp

theorem constant (n) (c : Prop) : pool n (fun _ => c) := by
  by_cases b : c
  · exact (unit n).same fun _ => iff_of_true trivial b
  exact (unit n).neg.same fun _ => by simp [b]

end
end Parity
