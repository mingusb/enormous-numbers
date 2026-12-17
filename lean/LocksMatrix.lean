import LocksAll
import DistancesClique

namespace Locks
open Classical
noncomputable section

universe u v w
variable {I : Type u} {J : Type v} {e : I → Object}
    {p q : I → Prop} {x y z : I → Object} {m n k : Nat}

open Distances (Table Row Position read legal columns matrix extend twin)

theorem answers.finite {A : Type v} (l : List A) {P : I → A → Prop}
    (s : ∀ x ∈ l, answers e (fun i => P i x) n) :
    answers e (fun i => ∀ x ∈ l, P i x) (n+l.length+3) := by
  induction l with
  | nil => exact ((answers.true e).raise (by omega)).change fun _ => by simp
  | cons x l ih =>
    have h := (s x List.mem_cons_self).and (ih (fun y u => s y (List.mem_cons_of_mem _ u)))
    exact (h.raise (by rw [List.length_cons]; omega)).change fun _ => by simp

def access (e : I → Object) (m : Nat) (a : I → Table) (n : Nat) :=
  ∀ i, i < m → computes e (fun t => row (a t i)) n

variable {a b : I → Table}

def cells (m : Nat) := (List.range m).flatMap fun i => columns.map fun c => (i,c)

theorem inCells {p} : p ∈ cells m ↔ legal m p := by
  rcases p with ⟨i,f⟩
  simp [cells,legal]

theorem cellCount (m) : (cells m).length = 92*m := by
  have t (l : List Nat) :
      (l.flatMap fun i => columns.map fun c => (i,c)).length = 92*l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,Distances.width,Nat.mul_succ,Nat.add_comm]
  simp [cells,t]

theorem access.compare (u : access e m a n) (p q : Position) (l : legal m p) (r : legal m q) :
    answers e (fun i => read (a i) p = read (a i) q) (n+23) := by
  obtain ⟨f,w,t⟩ := allColumns l.2
  obtain ⟨g,v,s⟩ := allColumns r.2
  have a₀ := (u _ l.1).bind (t.pull (fun i => a i p.1))
  have a₁ := (u _ r.1).bind (s.pull (fun i => a i q.1))
  exact ((a₀.same a₁).raise (by omega)).change fun i => (w _).exact (v _)

theorem sameMatrix {a b : Table} :
    (∀ p ∈ cells m, ∀ q ∈ cells m, (read a p = read a q ↔ read b p = read b q)) ↔
      matrix m a = matrix m b := by
  constructor
  · intro h
    funext p
    apply propext
    constructor
    · rintro ⟨s,t,w⟩
      exact ⟨s,t,(h _ (inCells.mpr s) _ (inCells.mpr t)).mp w⟩
    rintro ⟨s,t,w⟩
    exact ⟨s,t,(h _ (inCells.mpr s) _ (inCells.mpr t)).mpr w⟩
  intro h p r q s
  have w := congrFun h (p,q)
  simpa only [matrix,inCells.mp r,inCells.mp s,true_and] using Iff.of_eq w

theorem baseCase (u : access e m a n) (v : access e m b n) :
    answers e (fun i => twin m 0 (a i) (b i)) (n+184*m+33) := by
  have t := answers.finite (e:=e) (P:=fun i p => ∀ q ∈ cells m,
    (read (a i) p = read (a i) q ↔ read (b i) p = read (b i) q)) (cells m)
    (fun p h => answers.finite (P:=fun i q =>
      (read (a i) p = read (a i) q ↔ read (b i) p = read (b i) q)) (cells m)
      (fun q r => (u.compare p q (inCells.mp h) (inCells.mp r)).iff
        (v.compare p q (inCells.mp h) (inCells.mp r))))
  exact (t.raise (by rw [cellCount]; omega)).change fun _ => sameMatrix

end
end Locks
