import ColorEllis
import ColorRamsey

/-! The finite-sums theorem for arbitrary arity. A tuple is read in
order of the supports of its disjoint blocks. Blocks may omit indices. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal
open Ramsey

variable {U : Collection}

abbrev Test := List Nat → Prop
abbrev Task := Nat × Test

def big (U : Collection) : Nat → Test → Prop
  | 0,P => P []
  | k+1,P => U (fun x => big U k (fun w => P (x::w)))

theorem fiber (u : Ultra U) (f : Rate) {d} (b : ∀ i, f i < d) :
    ∃ c < d, U (fun i => f i = c) := by
  induction d generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (b 0))
  | succ d ih =>
    by_cases h : U (fun i => f i = d)
    · exact ⟨d,Nat.lt_succ_self _,h⟩
    have a := u.compl h
    obtain ⟨j,_,s⟩ := u.wide _ a 0
    have l : f j < d := by have := b j; unfold opp at s; omega
    -- Only the large set on which f avoids d is relevant.
    let g := fun i => if f i = d then f j else f i
    have v : ∀ i, g i < d := by
      intro i
      unfold g
      have := b i
      split <;> omega
    obtain ⟨c,t,w⟩ := ih g v
    refine ⟨c,by omega,u.up (u.meet a w) ?_⟩
    intro i r
    exact (ite_eq_right (show f i ≠ d from r.1) : g i = f i).symm.trans r.2

theorem uniform (u : Ultra U) (r d : Nat) (C : Paint) (h : ∀ w, C w < d) :
    ∃ c < d, big U r (fun w => C w = c) := by
  induction r generalizing C with
  | zero => exact ⟨C [],h _,rfl⟩
  | succ r ih =>
    have k (x) := ih (fun w => C (x::w)) (fun _ => h _)
    let f := fun i => choose (k i)
    obtain ⟨c,a,e⟩ := fiber u f (fun i => (choose_spec (k i)).1)
    refine ⟨c,a,?_⟩
    rw [big]
    apply u.up e
    intro i b
    rw [← b]
    exact (choose_spec (k i)).2

def consTest (x : Nat) (P : Test) : Test := fun w => P (x::w)
def mergeTest (x : Nat) (P : Test) : Test
  | [] => False
  | y::w => P (plus x y :: w)

def branch (x : Nat) : Task → List Task
  | (0,_) => []
  | (k+1,P) => [(k,consTest x P),(k+1,mergeTest x P)]

def valid (U : Collection) (p : Task) := big U p.1 p.2
def ready (U : Collection) (l : List Task) := ∀ p ∈ l, valid U p

theorem splitLarge (u : Ultra U) (e : mul U U = U) (p : Task) (v : valid U p) :
    U (fun x => ready U (branch x p)) := by
  rcases p with ⟨_|k,P⟩
  · exact u.all (by simp [ready,branch])
  let q := fun x => big U k (consTest x P)
  have a : U q := v
  have b : mul U U q := by rw [e]; exact a
  apply u.up (u.meet a b)
  intro i t p h
  simp only [branch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact t.1
  exact t.2

def grow (l : List Task) (x : Nat) := l ++ l.flatMap (branch x)

theorem canGrow (u : Ultra U) (e : mul U U = U) (l : List Task) (v : ready U l)
    (m : Nat) : ∃ x ≥ m, ready U (grow l x) := by
  let tests := l.map (fun p x => ready U (branch x p))
  have a : From U tests := by
    intro q h
    obtain ⟨p,b,rfl⟩ := List.mem_map.mp h
    exact splitLarge u e p (v p b)
  obtain ⟨x,t,r⟩ := u.joint tests a m
  refine ⟨x,t,?_⟩
  intro p h
  rcases List.mem_append.mp h with b|b
  · exact v p b
  obtain ⟨s,j,k⟩ := List.mem_flatMap.mp b
  exact r _ (List.mem_map.mpr ⟨s,j,rfl⟩) p k

inductive Packet (f : Rate) (N : Nat) : Nat → List Nat → Prop
  | done {i} : Packet f N i []
  | fresh {i j w} : i ≤ j → j < N → Packet f N (j+1) w → Packet f N i (f j :: w)
  | merge {i j y w} : i ≤ j → j < N → Packet f N (j+1) (y::w) →
      Packet f N i (plus (f j) y :: w)

theorem serves {f : Rate} {B : Nat → List Task}
    (ok : ∀ i, ready U (B i)) (step : ∀ i, B (i+1) = grow (B i) (f i))
    {N i w} (a : Packet f N i w) :
    ∀ P, (w.length,P) ∈ B i → P w := by
  have keep {i j} (h : i ≤ j) {p} (b : p ∈ B i) : p ∈ B j := by
    induction h with
    | refl => exact b
    | @step k _ ih => rw [step k]; exact List.mem_append_left _ ih
  have child {i j} (h : i ≤ j) {p} (b : p ∈ B i) {q} (r : q ∈ branch (f j) p) :
      q ∈ B (j+1) := by
    rw [step j]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,keep h b,r⟩)
  induction a with
  | @done i =>
    intro P r
    exact ok i _ r
  | @fresh i j w h _ _ ih =>
    intro P b
    exact ih (consTest (f j) P) (child h b (by simp [branch]))
  | @merge i j y w h _ _ ih =>
    intro P b
    exact ih (mergeTest (f j) P) (child h b (by simp [branch]))

def cost (f : Rate) : Nat → Nat
  | 0 => 0
  | k+1 => cost f k + f k + 1

/-- One increasing sequence works for all finite prefixes and all
ordered choices of separated nonempty blocks within each prefix. -/
theorem infinite (r d : Nat) (C : Paint) (b : ∀ w, C w < d) :
    ∃ f, Increases f ∧ (∀ i, cost f i ≤ f i) ∧
      ∃ c, ∀ N w, Packet f N 0 w → w.length = r → C w = c := by
  obtain ⟨U,u,e⟩ := idempotent
  obtain ⟨c,_,a⟩ := uniform u r d C b
  let P : Test := fun w => C w = c
  let State := Nat × Subtype (ready U)
  let init : State := (0,⟨[(r,P)],by
    intro p h
    rw [List.mem_singleton.mp h]
    exact a⟩)
  let next := fun s : State => canGrow u e s.2.val s.2.property s.1
  let x := fun s : State => choose (next s)
  let tr : State → State := fun s : State =>
    (s.1 + x s + 1,⟨grow s.2.val (x s),(choose_spec (next s)).2⟩)
  let z : Nat → State := Nat.rec init (fun _ s => tr s)
  let f := fun i => x (z i)
  let B := fun i => (z i).2.val
  have bound (i) : cost f i ≤ f i := by
    have t : cost f i = (z i).1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [cost,ih]
    rw [t]
    exact (choose_spec (next (z i))).1
  have inc : Increases f := by
    apply increasesOfStep
    intro i
    have h := bound (i+1)
    rw [cost] at h
    omega
  refine ⟨f,inc,bound,c,?_⟩
  intro N w l t
  apply serves (B:=B) (fun i => (z i).2.property) (fun _ => rfl) l P
  rw [t]
  exact List.mem_cons_self

end Blocks

end
end TreeColors
