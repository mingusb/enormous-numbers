import ColorPalette

namespace TreeColors
open Classical
noncomputable section
namespace Bid
open Machine Scan

abbrev Arena := Nat → Nat → Nat → Nat → Prop

inductive Win (T : Arena) : Nat → Prop
  | move {s} (a : Nat) (total : ∀ b, ∃ r, T s a b r)
      (next : ∀ b u, T s a b (u+1) → Win T u) : Win T s

def opening (T : Arena) (s a : Nat) :=
  (∀ b, ∃ r, T s a b r) ∧ ∀ b u, T s a b (u+1) → Win T u

def rules (g : Box) : Arena := Eval g.q g.d

def score (n : Nat) (g : Box) (k : Nat) :=
  Size n g ∧ ∃ m, Eval g.p g.e n 0 0 m ∧
    opening (rules g) (2*m) k ∧ ∀ j, opening (rules g) (2*m) j → k ≤ j

def stake (n) := peak (fun k => ∃ g, score n g k)
end Bid

def fiftyEighthEntry := Bid.stake fiftySeventhEntry

namespace Bid
open Machine Scan
inductive Fixed (T : Arena) (f : Rate) : Nat → Prop
  | play {s} (total : ∀ b, ∃ r, T s (f s) b r)
      (next : ∀ b u, T s (f s) b (u+1) → Fixed T f u) : Fixed T f s

variable {T : Arena} {f : Rate} {s : Nat}

theorem forget (w : Fixed T f s) : Win T s := by
  induction w with
  | @play t h _ ih => exact .move (f t) h ih

theorem universal (T : Arena) :
    ∃ f, ∀ s, (∃ g, Fixed T g s) → Fixed T f s := by
  have q (i) : ∃ g, (∃ h, Fixed T h i) → Fixed T g i := by
    by_cases e : ∃ h, Fixed T h i
    · exact ⟨choose e,fun _ => choose_spec e⟩
    exact ⟨fun _ => 0,fun a => False.elim (e a)⟩
  let g i := choose (q i)
  let first t := minimum (fun i => Fixed T (g i) t)
  let f : Rate := fun t => g (first t) t
  have merge (i) : ∀ t, Fixed T (g i) t → Fixed T f t := by
    induction i using Nat.strongRecOn with
    | ind i earlier =>
      intro t e
      induction e with
      | @play t reply next ih =>
        have w := minimumSpec (P:=fun j => Fixed T (g j) t) ⟨i,.play reply next⟩
        have l : first t ≤ i := w.2 i (.play reply next)
        rcases Nat.lt_or_eq_of_le l with h|h
        · exact earlier _ h _ w.1
        have eq : f t = g i t := by unfold f;rw [h]
        exact .play (by rw [eq];exact reply) (by rw [eq];exact ih)
  exact ⟨f,fun t h => merge t t (choose_spec (q t) h)⟩

theorem replace (a : Nat) (h : ¬Fixed T f s) {t} (w : Fixed T f t) :
    Fixed T (fun i => if i=s then a else f i) t := by
  induction w with
  | @play t reply next ih =>
    have e : t ≠ s := by intro e;subst t;exact h (.play reply next)
    exact .play (by rw [ite_eq_right e];exact reply) (by rw [ite_eq_right e];exact ih)

theorem strategies (T : Arena) : ∃ f, ∀ t, Win T t ↔ Fixed T f t := by
  obtain ⟨f,h⟩ := universal T
  refine ⟨f,fun t => ⟨?_,forget⟩⟩
  intro v
  induction v with
  | @move s a total _ ih =>
    by_cases e : Fixed T f s
    · exact e
    apply h
    refine ⟨fun i => if i=s then a else f i,.play ?_ ?_⟩
    · simp only [ite_true];exact total
    simp only [ite_true]
    exact fun b u p => replace a e (ih b u p)

def blocks (T : Arena) (s a b : Nat) :=
  (¬∃ r, T s a b r) ∨ ∃ u, T s a b (u+1) ∧ ¬Win T u

theorem defense (T : Arena) : ∃ g : Nat → Rate, ∀ s, ¬Win T s → ∀ a, blocks T s a (g s a) := by
  have respond (s a) : ∃ b, ¬Win T s → blocks T s a b := by
    by_cases p : Win T s
    · exact ⟨0,fun n => False.elim (n p)⟩
    apply Classical.byContradiction
    intro no
    have h (b) : ¬blocks T s a b := fun v => no ⟨b,fun _ => v⟩
    exact p (.move a (fun b => Classical.byContradiction (fun e => h b (Or.inl e)))
      (fun b u e => Classical.byContradiction (fun n => h b (Or.inr ⟨u,e,n⟩))))
  exact ⟨fun s a => choose (respond s a),fun s h a => choose_spec (respond s a) h⟩

theorem single {n g i j} (p : score n g i) (q : score n g j) : i = j := by
  obtain ⟨_,m,e,u,h⟩ := p
  obtain ⟨_,r,t,v,k⟩ := q
  obtain rfl := unique e t
  exact Nat.le_antisymm (h _ v) (k _ u)

theorem ceiling (n : Nat) : ∃ m, ∀ k, (∃ b, score n b k) → k ≤ m := by
  let l := pool n
  let boxes := l.flatMap (fun p => l.flatMap (fun e =>
    l.flatMap (fun q => l.map (Box.mk p e q))))
  obtain ⟨m,q⟩ := boundOn boxes (score n) (fun _ _ _ p r => single p r)
  refine ⟨m,?_⟩
  rintro k ⟨b,p⟩
  obtain ⟨u,v⟩ := p.1
  apply q b _ k p
  exact List.mem_flatMap.mpr ⟨b.p,cover n _ (by omega),List.mem_flatMap.mpr
    ⟨b.e,cover n _ (by omega),List.mem_flatMap.mpr
      ⟨b.q,cover n _ (by omega),List.mem_map.mpr ⟨b.d,cover n _ (by omega),rfl⟩⟩⟩⟩

end Bid

end
end TreeColors
