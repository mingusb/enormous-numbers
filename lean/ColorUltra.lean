import ColorMaximal

/-! Free ultrafilters on the natural numbers, built from finite
intersection constraints. -/
namespace TreeColors
open Classical
noncomputable section
namespace Blocks
open Maximal

abbrev SetN := Nat → Prop
abbrev Collection := SetN → Prop
def Hit (l : List SetN) (i : Nat) := ∀ p ∈ l, p i
def From (F : Collection) (l : List SetN) := ∀ p ∈ l, F p
def Joint (F : Collection) :=
  ∀ l, From F l → ∀ k, ∃ i ≥ k, Hit l i

def both (p q : SetN) : SetN := fun i => p i ∧ q i
def opp (p : SetN) : SetN := fun i => ¬p i

structure Ultra (U : Collection) : Prop where
  wide : ∀ p, U p → ∀ n, ∃ i ≥ n, p i
  up : ∀ {p q}, U p → Sub p q → U q
  meet : ∀ {p q}, U p → U q → U (both p q)
  either : ∀ p, U p ∨ U (opp p)

variable {F U V : Collection}

theorem gather {X : Type} {C : Family (Family X)} (c : Chain C) (r : ∃ s, C s)
    (l : List X) (h : ∀ p ∈ l, union C p) : ∃ s, C s ∧ ∀ p ∈ l, s p := by
  induction l with
  | nil =>
    obtain ⟨s,b⟩ := r
    exact ⟨s,b,by simp⟩
  | cons a l ih =>
    obtain ⟨s,b,u⟩ := ih (fun _ p => h _ (List.mem_cons_of_mem _ p))
    obtain ⟨t,d,v⟩ := h _ List.mem_cons_self
    rcases c b d with w|w
    · refine ⟨t,d,?_⟩
      intro p l
      rcases List.mem_cons.mp l with rfl|e
      · exact v
      exact w (u p e)
    refine ⟨s,b,?_⟩
    intro p l
    rcases List.mem_cons.mp l with rfl|e
    · exact w v
    exact u p e

theorem fromJoin {l m : List SetN} (a : From F l) (b : From F m) : From F (l++m) :=
  fun p h => (List.mem_append.mp h).elim (a p) (b p)

theorem projectLeft {l m : List SetN} {i} (h : Hit (l++m) i) : Hit l i :=
  fun p e => h p (List.mem_append_left _ e)

theorem projectRight {l m : List SetN} {i} (h : Hit (l++m) i) : Hit m i :=
  fun p e => h p (List.mem_append_right _ e)

theorem compatible {p : SetN} (h : ∀ l, From U l → ∀ n, ∃ i ≥ n, Hit l i ∧ p i) :
    Joint (fun q => U q ∨ q = p) := by
  intro l e n
  let s := l.filter (fun q => decide (U q))
  have a : From U s := fun _ b => of_decide_eq_true (List.mem_filter.mp b).2
  obtain ⟨i,k,t,b⟩ := h s a n
  refine ⟨i,k,?_⟩
  intro q w
  rcases e q w with u|rfl
  · exact t q (List.mem_filter.mpr ⟨w,decide_eq_true u⟩)
  exact b

theorem maximalJoint (h : Joint F) :
    ∃ U, Sub F U ∧ Joint U ∧ ∀ V, Joint V → Sub U V → Sub V U := by
  let P := fun V : Collection => Joint (fun p => F p ∨ V p)
  have stable : ∀ C, Chain C → (∀ a, C a → P a) → P (union C) := by
    intro C c a l e n
    let s := l.filter (fun q => decide (¬F q))
    by_cases r : ∃ V, C V
    · have m : From (union C) s := by
        intro q w
        obtain ⟨b,t⟩ := List.mem_filter.mp w
        exact (e _ b).resolve_left (of_decide_eq_true t)
      obtain ⟨V,b,u⟩ := gather c r s m
      apply a V b l _ n
      intro q w
      by_cases v : F q
      · exact .inl v
      exact .inr (u _ (List.mem_filter.mpr ⟨w,decide_eq_true v⟩))
    apply h l _ n
    intro q w
    exact (e q w).resolve_right (fun ⟨V,b,_⟩ => r ⟨V,b⟩)
  obtain ⟨U,u,b⟩ := maximal P stable
  refine ⟨fun p => F p ∨ U p,fun _ v => .inl v,u,?_⟩
  intro V e sub p v
  have w : P V := by
    intro l z n
    exact e l (fun q r => (z q r).elim (fun t => sub (.inl t)) id) n
  exact .inr (b V w (fun _ t => sub (.inr t)) v)

theorem extend (h : Joint F) : ∃ U, Ultra U ∧ Sub F U := by
  obtain ⟨U,sub,w,mx⟩ := maximalJoint h
  have put (p : SetN) (e : ∀ l, From U l → ∀ n, ∃ i ≥ n, Hit l i ∧ p i) : U p :=
    mx _ (compatible e) (fun _ v => .inl v) (show U p ∨ p = p from .inr rfl)
  have cons {p : SetN} {l} (u : U p) (a : From U l) : From U (p::l) := by
    intro q b
    rcases List.mem_cons.mp b with rfl|r
    · exact u
    exact a q r
  refine ⟨U,⟨?_,?_,?_,?_⟩,sub⟩
  · intro p u n
    obtain ⟨i,t,b⟩ := w [p] (cons u (by simp [From])) n
    exact ⟨i,t,b _ List.mem_cons_self⟩
  · intro p q u s
    apply put
    intro l a n
    obtain ⟨i,t,b⟩ := w _ (cons u a) n
    exact ⟨i,t,fun r h => b r (List.mem_cons_of_mem _ h),s (b _ List.mem_cons_self)⟩
  · intro p q u v
    apply put
    intro l a n
    obtain ⟨i,t,b⟩ := w _ (cons u (cons v a)) n
    exact ⟨i,t,fun r h => b r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
      b _ List.mem_cons_self,b _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  intro p
  by_cases v : U (opp p)
  · exact .inr v
  left
  apply put
  intro l a n
  apply Classical.byContradiction
  intro e
  apply v
  apply put
  intro m b k
  obtain ⟨i,t,z⟩ := w _ (fromJoin a b) (n+k)
  exact ⟨i,by omega,projectRight z,fun s => e ⟨i,by omega,projectLeft z,s⟩⟩

namespace Ultra

theorem clean (u : Ultra U) {p} (a : U p) (b : U (opp p)) : False := by
  obtain ⟨_,_,e,t⟩ := u.wide _ (u.meet a b) 0
  exact t e

theorem compl (u : Ultra U) {p} (a : ¬U p) : U (opp p) := (u.either p).resolve_left a

theorem all (u : Ultra U) {p} (a : ∀ i, p i) : U p := by
  apply Classical.byContradiction
  intro b
  obtain ⟨i,_,e⟩ := u.wide _ (u.compl b) 0
  exact e (a i)

theorem tail (u : Ultra U) (n : Nat) : U (fun i => n ≤ i) := by
  apply Classical.byContradiction
  intro b
  obtain ⟨_,a,e⟩ := u.wide _ (u.compl b) n
  exact e a

theorem eq (u : Ultra U) (v : Ultra V) (a : Sub U V) : U = V := by
  funext p
  apply propext
  refine ⟨fun e => a e,fun e => ?_⟩
  apply Classical.byContradiction
  intro b
  exact v.clean e (a (u.compl b))

theorem hit (u : Ultra U) {l} (a : From U l) : U (Hit l) := by
  induction l with
  | nil => exact u.all (by simp [Hit])
  | cons p l ih =>
    have e := ih (fun q b => a q (List.mem_cons_of_mem _ b))
    apply u.up (u.meet (a p List.mem_cons_self) e)
    intro i b q t
    rcases List.mem_cons.mp t with rfl|s
    · exact b.1
    exact b.2 q s

theorem joint (u : Ultra U) : Joint U := fun _ h => u.wide _ (u.hit h)

end Ultra

end Blocks

end
end TreeColors
