import ColorBaton

namespace TreeColors
noncomputable section
namespace Revision
open Query Machine Scan

abbrev Policy := Tape → Nat → Bool
def causal (p : Policy) := ∀ x y t, Agree t x y → p x t = p y t
def flips (g : Tape) : Nat → Nat
  | 0 => 0
  | t+1 => flips g t + if g t = g (t+1) then 0 else 1
def bit (s : Nat) := decide (s%2 = 1)

def runs (n : Nat) (b : Box) (x : Tape) (s : Rate) :=
  Eval b.p b.e n 0 0 (s 0) ∧ ∀ t, Scan.read b x t (s t) (s (t+1))
def learns (n : Nat) (b : Box) (p : Policy) :=
  causal p ∧ ∀ x, ∃ s, runs n b x s ∧ ∃ i, ∀ t, i ≤ t → p x t = bit (s t)
def enough (n : Nat) (b : Box) (k : Nat) :=
  ∃ p, learns n b p ∧ ∀ x t, flips (p x) t ≤ k
def score (n : Nat) (b : Box) (k : Nat) :=
  Size n b ∧ enough n b k ∧ ∀ j, enough n b j → k ≤ j
def worst (n) := peak (fun k => ∃ b, score n b k)

end Revision

def fiftyFifthEntry := Revision.worst fiftyFourthEntry

namespace Revision
open Query Machine Scan

theorem determinate {n b x s u} (a : runs n b x s) (v : runs n b x u) : s = u := by
  funext t
  induction t with
  | zero => exact unique a.1 v.1
  | succ t ih =>
    have q := a.2 t
    rw [ih] at q
    exact unique q (v.2 t)

theorem increasing (g : Tape) {u v} (h : u ≤ v) : flips g u ≤ flips g v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [flips];omega

theorem charge (g : Tape) {u v} (h : u ≤ v) (r : g u ≠ g v) : flips g u < flips g v := by
  induction h with
  | refl => contradiction
  | @step v l ih =>
    rw [flips]
    split
    · rename_i e
      exact ih (by rwa [e])
    exact Nat.succ_le_succ (increasing g l)

theorem settles (p : Policy) {k} (a : ∀ x t, flips (p x) t ≤ k) (x) :
    ∃ i, ∀ t, i ≤ t → p x t = p x i := by
  have q := hasPeak (P:=fun i => ∃ t, flips (p x) t = i)
    (b:=k) (by rintro i ⟨t,rfl⟩;exact a x t) ⟨_,0,rfl⟩
  obtain ⟨⟨u,e⟩,h⟩ := q
  refine ⟨u,fun t l => ?_⟩
  apply Classical.byContradiction
  intro ne
  have r := charge (p x) l (Ne.symm ne)
  rw [e] at r
  exact Nat.not_lt_of_ge (h _ ⟨t,rfl⟩) r

theorem ceiling (n : Nat) : ∃ m, ∀ k, (∃ b, score n b k) → k ≤ m := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  obtain ⟨m,q⟩ := boundOn boxes (score n)
    (fun _ _ _ p r => Nat.le_antisymm (p.2.2 _ r.2.1) (r.2.2 _ p.2.1))
  refine ⟨m,?_⟩
  rintro k ⟨b,p⟩
  obtain ⟨u,v⟩ := p.1
  apply q b _ k p
  exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩

end Revision

end
end TreeColors
