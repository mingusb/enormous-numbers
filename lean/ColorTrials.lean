import ColorDesk

namespace TreeColors
noncomputable section
namespace Trials
open Desk Cmd

def answers (f : Rate) (n : Nat) (p : Cmd) (i : Nat) :=
  ∃ v, Run f p [n,i] [v] ∧ 0 < v

def testable (f : Rate) (n : Nat) (p : Cmd) :=
  depth p ≤ 2*n ∧ ∀ i, ∃ v, Run f p [n,i] [v]

def enough (f : Rate) (n k : Nat) :=
  ∀ p q, testable f n p → testable f n q →
    (∀ i, i < k → (answers f n p i ↔ answers f n q i)) →
    ∀ i, answers f n p i ↔ answers f n q i

def length (f n) := minimum (enough f n)
def run := length CircuitTowers.moves
end Trials

def seventyEighthEntry := Trials.run seventySeventhEntry

namespace Trials
open Desk Cmd

theorem uniform {α : Type} (l : List α) (P : α → Nat → Prop) :
    ∃ k, ∀ a ∈ l, (∀ i, i < k → P a i) → ∀ i, P a i := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,u⟩ := ih
    by_cases h : ∀ i, P x i
    · refine ⟨k,?_⟩
      intro a e g
      rcases List.mem_cons.mp e with rfl|e
      · exact h
      exact u a e g
    obtain ⟨j,v⟩ := Classical.not_forall.mp h
    refine ⟨k+j+1,?_⟩
    intro a e g
    rcases List.mem_cons.mp e with rfl|e
    · exact False.elim (v (g j (by omega)))
    exact u a e (fun i w => g i (by omega))

theorem exactLength (f n) :
    enough f n (length f n) ∧ ∀ k, enough f n k → length f n ≤ k := by
  apply minimumSpec
  let l := pool (2*n)
  obtain ⟨k,h⟩ := uniform (l.flatMap (fun p => l.map (Prod.mk p)))
    (fun a i => answers f n a.1 i ↔ answers f n a.2 i)
  refine ⟨k,fun p q u v => h (p,q) ?_⟩
  exact List.mem_flatMap.mpr ⟨p,covers u.1,List.mem_map.mpr ⟨q,covers v.1,rfl⟩⟩

theorem positive {f p n i v} (u : Run f p [n,i] [v]) :
    answers f n p i ↔ 0 < v := by
  constructor
  · rintro ⟨w,t,a⟩
    have e : w = v := (List.cons.inj (unique t u)).1
    exact e ▸ a
  exact fun a => ⟨v,u,a⟩

theorem delayed {f p n v} (u : Solves f p n v) (i) :
    Run f (seq (call p) sub) [n,i] [i-v] := .seq (.call u) .sub

theorem last {f n k} (e : length f n = k+1) :
    ∃ p q, testable f n p ∧ testable f n q ∧
      (∀ i, i < k → (answers f n p i ↔ answers f n q i)) ∧
      ¬ (answers f n p k ↔ answers f n q k) := by
  apply Classical.byContradiction
  intro h
  have s := exactLength f n
  have r : enough f n k := by
    intro p q a b u
    apply s.1 p q a b
    intro i l
    by_cases t : i < k
    · exact u i t
    have d : i=k := by omega
    subst i
    exact Classical.byContradiction (fun z => h ⟨p,q,a,b,u,z⟩)
  have := s.2 k r
  omega

theorem strict (f : Rate) : Escapes (length f) f := by
  intro n h p v d u
  have a : testable f n (seq (call p) sub) :=
    ⟨by simp only [depth]; omega,fun i => ⟨_,delayed u i⟩⟩
  have b : testable f n reset := ⟨by change 1 ≤ 2*n; omega,fun _ => ⟨0,.reset⟩⟩
  have g (i) : (answers f n (seq (call p) sub) i ↔ answers f n reset i) ↔ i ≤ v := by
    rw [positive (delayed u i),positive (.reset : Run f reset [n,i] [0])]
    omega
  apply Nat.lt_of_not_ge
  intro l
  have e := (exactLength f n).1 _ _ a b (fun i t => (g i).mpr (by omega)) (v+1)
  exact Nat.lt_irrefl _ ((g _).mp e)

end Trials

end
end TreeColors
