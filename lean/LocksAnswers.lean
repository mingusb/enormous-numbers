import LocksCompute

namespace Locks
open Classical
noncomputable section

universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

theorem answers.not (u : answers e p n) : answers e (fun i => ¬ p i) (n+1) := by
  obtain ⟨r,t,w⟩ := u
  exact ⟨_,t.neg,fun i b => not_congr (w i b)⟩

theorem answers.and (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i ∧ q i) (max n m+1) := by
  obtain ⟨r,t,w⟩ := u
  obtain ⟨s,z,h⟩ := v
  exact ⟨_,t.inter z,fun i b => and_congr (w i b) (h i b)⟩

theorem answers.imp (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i → q i) (max n m+3) :=
  ((u.and v.not).not.raise (by omega)).change fun _ => by simp

theorem answers.or (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i ∨ q i) (max n m+3) :=
  ((u.not.and v.not).not.raise (by omega)).change fun i => by by_cases a : p i <;> simp [a]

theorem answers.iff (u : answers e p n) (v : answers e q m) :
    answers e (fun i => p i ↔ q i) (max n m+4) :=
  (((u.imp v).and (v.imp u)).raise (by omega)).change fun _ =>
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem answers.true (e : I → Object) : answers e (fun _ => True) 3 :=
  ⟨_,anyRule,fun _ _ => Iff.rfl⟩

theorem computes.test {r} (v : made r k) (u : computes e x n) (t : computes e y m) :
    answers e (fun i => r (x i) (y i)) (max n (max m k)+6) := by
  obtain ⟨f,a,b⟩ := u
  obtain ⟨g,c,d⟩ := t
  refine ⟨_,(((a.seq v).inter c).seq anyRule).raise (by omega),?_⟩
  intro i j
  simp only [through,anyEdge,and_true,meet,b,d,exists_eq_left,exists_eq_right]

theorem computes.same (u : computes e x n) (t : computes e y m) :
    answers e (fun i => x i = y i) (max n m+6) :=
  (computes.test eqRule u t).raise (by omega)

theorem computes.existsRight {r} (v : made r k) (u : computes e x n) :
    answers e (fun i => ∃ y, r (x i) y) (max n k+5) := by
  obtain ⟨f,a,b⟩ := u
  refine ⟨_,((a.seq v).seq anyRule).raise (by omega),?_⟩
  intro i j
  simp only [through,b,exists_eq_left,anyEdge,and_true]

theorem computes.when (u : computes e x n) (v : computes e y m) (w : answers e p k)
    (h : ∀ i, (p i → x i = z i) ∧ (¬ p i → y i = z i)) :
    computes e z (max n (max m k)+5) := by
  obtain ⟨f,a,b⟩ := u
  obtain ⟨g,c,d⟩ := v
  obtain ⟨t,r,s⟩ := w
  refine ⟨_,(((a.inter r).neg.inter (c.inter r.neg).neg).neg).raise (by omega),?_⟩
  intro i j
  by_cases e : p i
  · simp [outside,meet,b,d,s,e,(h i).1 e]
  simp [outside,meet,b,d,s,e,(h i).2 e]

end
end Locks
