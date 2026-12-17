import ParityFiling

/-! A full committee is checked by a polynomial on the earlier
votes. A single zero-slice test handles all completions together. -/

namespace Parity
open Classical
noncomputable section

open Caucus (Roster Vote Conflict Role full)

theorem check (v : Roster) (r : Conflict) (g : Nat → Tensor) {n} (h : ∀ i ∈ v, pool n (g i)) :
    pool n (fun s => full r v (fun i => g i s)) := by
  let accept := fun x y s => g x s → g y s → r x y → x = y
  let covers := fun x y s => r x y ∧ g y s
  have one (x) (u : x ∈ v) : pool n (fun s => ∀ y ∈ v, accept x y s) :=
    allAt v (accept x) (fun y a => (h _ u).implies ((h _ a).implies (constant _ _)))
  have two (x) : pool n (fun s => ∃ y ∈ v, covers x y s) :=
    someAt v (covers x) (fun _ a => (constant _ _).times (h _ a))
  exact (allAt _ _ one).times (allAt v _ fun x _ => two x)

theorem closure {n} {v : Roster} {a : Nat → Vote} (h : ∀ i ∈ v, readsVote n (a i))
    (r : Conflict) (u : List Role) : readsVote (n+1) (Caucus.session v r u a) := by
  intro e k
  have b := check v r (fun i s => a i (pull e s)) (fun i d => h i d e k)
  apply (b.neg.image (u.map e) false).neg.same
  intro s
  constructor
  · intro p f q
    apply Classical.byContradiction
    intro y
    refine p ⟨_,matchOpen e q,?_⟩
    simpa only [matchProfile k] using y
  rintro p ⟨t,c,z⟩
  exact z (p _ (matchBack k c))

theorem ballot {n p} (h : Caucus.ballot n p) : readsVote (6+n) p := by
  induction n generalizing p with
  | zero =>
    rw [Caucus.ballot] at h
    obtain ⟨w,u,rfl⟩ := h
    exact file u
  | succ n ih =>
    rw [Caucus.ballot] at h
    obtain ⟨v,r,u,a,_,b,rfl⟩ := h
    exact closure (v:=v) (a:=a) (fun i x => ih (b i x)) _ _

end
end Parity
