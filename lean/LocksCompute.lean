import LocksCore

/-! Local computations have exact graphs on every input in their
promised domain. A condition is represented by a relation with
all possible targets on a true input and no targets otherwise. -/
namespace Locks
open Classical
noncomputable section

universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

def computes (e x : I → Object) (n : Nat) :=
  ∃ r, made r n ∧ ∀ i b, r (e i) b ↔ b = x i

def answers (e : I → Object) (p : I → Prop) (n : Nat) :=
  ∃ r, made r n ∧ ∀ i b, r (e i) b ↔ p i

theorem computes.raise (t : computes e x n) (v : n ≤ m) : computes e x m := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t.raise v,u⟩

theorem answers.raise (t : answers e p n) (v : n ≤ m) : answers e p m := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t.raise v,u⟩

theorem computes.change (t : computes e x n) (v : ∀ i, x i = y i) : computes e y n :=
  funext v ▸ t

theorem answers.change (t : answers e p n) (v : ∀ i, p i ↔ q i) : answers e q n := by
  rw [← funext fun i => propext (v i)]
  exact t

theorem computes.pull (t : computes e x n) (a : J → I) :
    computes (fun j => e (a j)) (fun j => x (a j)) n := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t,fun j => u _⟩

theorem answers.pull (t : answers e p n) (a : J → I) :
    answers (fun j => e (a j)) (fun j => p (a j)) n := by
  obtain ⟨r,t,u⟩ := t
  exact ⟨r,t,fun j => u _⟩

theorem computes.self (e : I → Object) : computes e e 0 :=
  ⟨_,eqRule,fun _ _ => eq_comm⟩

theorem computes.step {r : Rel} (t : computes e x n)
    (u : made r m) (v : ∀ i b, r (x i) b ↔ b = y i) :
    computes e y (max n m + 1) := by
  obtain ⟨s,w,h⟩ := t
  refine ⟨_,w.seq u,?_⟩
  intro i b
  simp only [through,h,exists_eq_left,v]

theorem computes.bind (u : computes e x n) (t : computes x y m) :
    computes e y (max n m+1) := by
  obtain ⟨_,r,s⟩ := t
  exact u.step r s

theorem computes.branch (u : computes e x n) (t : answers x p m) :
    answers e p (max n m+1) := by
  obtain ⟨s,w,h⟩ := u
  obtain ⟨r,a,b⟩ := t
  refine ⟨_,w.seq a,?_⟩
  intro i j
  simp only [through,h,exists_eq_left,b]

theorem computes.join (u : computes e x n) (t : computes e y m) :
    computes e (fun i => Object.pair (x i) (y i)) (max n m+3) := by
  obtain ⟨r,w,h⟩ := u
  obtain ⟨s,a,b⟩ := t
  refine ⟨_,((w.seq leftRule.rev).inter (a.seq rightRule.rev)).raise (by omega),?_⟩
  intro i j
  simp only [meet,through,h,b,exists_eq_left,backwards,left,right]
  cases j <;> simp

theorem pairLeft (x y : I → Object) :
    computes (fun i => Object.pair (x i) (y i)) x 0 :=
  ⟨_,leftRule,fun i j => by simp [left,eq_comm]⟩

theorem pairRight (x y : I → Object) :
    computes (fun i => Object.pair (x i) (y i)) y 0 :=
  ⟨_,rightRule,fun i j => by simp [right,eq_comm]⟩

theorem computes.left (u : computes e (fun i => Object.pair (x i) (y i)) n) :
    computes e x (n+1) := by simpa using u.bind (pairLeft x y)

theorem computes.right (u : computes e (fun i => Object.pair (x i) (y i)) n) :
    computes e y (n+1) := by simpa using u.bind (pairRight x y)

end
end Locks
