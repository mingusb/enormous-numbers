import ColorRelative

/-! Recover a binary word after one unknown deletion using a checksum.
Positions start at one. The checksum adds the positions containing a one. -/
namespace TreeColors
noncomputable section
namespace Deletion

abbrev Word := List Bool

def ones : Word → Nat
  | [] => 0
  | b::s => b.toNat + ones s

def sum : Word → Nat
  | [] => 0
  | b::s => sum s + ones (b::s)

inductive Put (b : Bool) : Word → Word → Prop where
  | front {s} : Put b s (b::s)
  | later {x s t} : Put b s t → Put b (x::s) (x::t)

def correct (m k : Nat) :=
  0 < k ∧ ∀ (s : Word) b c t u, s.length+1=m →
    Put b s t → Put c s u → sum t % k = sum u % k → t=u

variable {b c : Bool} {s t u : Word}

theorem count (h : Put b s t) : ones t = b.toNat + ones s := by
  induction h with
  | front => rfl
  | later _ ih => simp only [ones,ih];omega

theorem within (s : Word) : ones s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons b s ih =>
    cases b <;> simp [ones] <;> omega

theorem bounds (h : Put b s t) :
    sum s ≤ sum t ∧ sum t ≤ sum s+s.length+1 ∧
    (b=false → sum t ≤ sum s+ones s) ∧
    (b=true → sum s+ones s < sum t) := by
  induction h with
  | @front s =>
    have u := within s
    cases b <;> simp [sum,ones] <;> omega
  | @later x s t h ih =>
    have g := count h
    cases b <;> cases x <;> simp [sum,ones] at * <;> omega

theorem first (h : Put b s t) (e : sum t = sum (b::s)) : t=b::s := by
  induction h with
  | front => rfl
  | @later x s t h ih =>
    have g := count h
    have a := bounds h
    have u : x=b := by
      cases b <;> cases x <;> simp [sum,ones] at * <;> omega
    subst x
    have z : sum t = sum (b::s) := by
      simp only [sum,ones] at e ⊢
      omega
    rw [ih z]

theorem unique (h : Put b s t) (a : Put c s u) (e : sum t = sum u) : t=u := by
  have d : b=c := by
    have p := bounds h
    have q := bounds a
    cases b <;> cases c <;> simp at * <;> omega
  subst c
  induction h generalizing u with
  | front => exact (first a e.symm).symm
  | @later x s t h ih =>
    cases a with
    | front => exact first (.later h) e
    | @later _ _ w g =>
      simp only [sum,ones,count h,count g] at e
      rw [ih (Nat.add_right_cancel e) g]

theorem noWrap {x y k : Nat} (p : x ≤ y) (s : y < x+k)
    (e : x%k=y%k) : x=y := by
  apply Nat.le_antisymm p
  apply Nat.le_of_not_gt
  intro q
  have := Nat.le_of_dvd (by omega : 0 < y-x) (Clocks.cancel e)
  omega

theorem enough {m k} (p : m < k) : correct m k := by
  refine ⟨by omega,?_⟩
  intro s b c t u l h a g
  apply unique h a
  have q := bounds h
  have r := bounds a
  rcases Nat.le_total (sum t) (sum u) with i|i
  · exact noWrap i (by omega) g
  exact (noWrap i (by omega) g.symm).symm

def zeros (n : Nat) : Word := List.replicate n false

theorem black (n) :
    (zeros n).length = n ∧ ones (zeros n)=0 ∧ sum (zeros n)=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have z : zeros (n+1) = false::zeros n := List.replicate_succ
    rw [z]
    simp [ones,sum,ih.1,ih.2.1,ih.2.2]

theorem spike {n i} (p : i ≤ n) :
    ∃ t, Put true (zeros n) t ∧ sum t=i+1 := by
  induction i generalizing n with
  | zero =>
    exact ⟨_,.front,by simp [sum,ones,(black n).2.1,(black n).2.2]⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t,u,e⟩ := ih (by omega : i ≤ n)
      have z : zeros (n+1) = false::zeros n := List.replicate_succ
      rw [z]
      exact ⟨_,.later u,by simp [sum,ones,e,count u,(black n).2.1]⟩

theorem sharp {m k} : correct m k ↔ m < k := by
  refine ⟨?_,enough⟩
  intro h
  have l := h.1
  apply Nat.lt_of_not_ge
  intro a
  obtain ⟨t,p,e⟩ := spike (by omega : k-1 ≤ m-1)
  have w : sum t=k := by omega
  have g : sum (false::zeros (m-1))=0 := by
    simp [sum,ones,(black (m-1)).2.1,(black (m-1)).2.2]
  have eq := h.2 _ true false _ _ (by rw [(black (m-1)).1];omega)
    p .front (by rw [w,g,Nat.mod_self,Nat.zero_mod])
  rw [eq,g] at w
  omega

open Desk

def supports (f n k) := ∀ m, Spectrum f n m → correct m k
def price (f n) := minimum (supports f n)

theorem optimal (f n) :
    supports f n (price f n) ∧ ∀ k, supports f n k → price f n ≤ k := by
  obtain ⟨b,q⟩ := bounded f n
  exact minimumSpec ⟨b+1,fun m h => enough (Nat.lt_succ_of_le (q m h))⟩

theorem strict : Summit.Lift price := by
  intro f n _ p v d s
  exact sharp.mp ((optimal f n).1 v ⟨p,by omega,s⟩)

end Deletion

end
end TreeColors
