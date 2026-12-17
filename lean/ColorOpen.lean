import ColorShuffle

namespace TreeColors
open Classical
noncomputable section
namespace OpenSet
open Blocks Ramsey

variable {U : Collection} {A : Type}
abbrev tail (x : Rate) := fun i => x (i+1)

def obey (test : A → SetN) (advance : A → Nat → A) : Nat → A → Rate → Prop
  | 0,_,_ => True
  | k+1,a,x => test a (x 0) ∧ obey test advance k (advance a (x 0)) (tail x)

theorem fusion (u : Ultra U) (test : A → SetN) (advance : A → Nat → A)
    (good : ∀ a, U (test a)) (initial : List A) :
    ∃ f, Increases f ∧ ∀ g, Increases g → ∀ a ∈ initial, ∀ k, obey test advance k a (f ∘ g) := by
  have pick (P : Nat × List A) : ∃ n, P.1 ≤ n ∧ ∀ a ∈ P.2, test a n := by
    have t : From U (P.2.map test) := by
      intro p h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact good _
    obtain ⟨n,v,e⟩ := u.joint _ t P.1
    exact ⟨n,v,fun a l => e _ (List.mem_map.mpr ⟨a,l,rfl⟩)⟩
  let move := fun P : Nat × List A =>
    let n := choose (pick P)
    (n+1,P.2 ++ P.2.map (fun a => advance a n))
  let s := fun i => repeatOp move i (0,initial)
  let f := fun i => choose (pick (s i))
  have ab (i) : f i < f (i+1) := (choose_spec (pick (s (i+1)))).1
  have keep {a i j} (h : i ≤ j) (l : a ∈ (s i).2) : a ∈ (s j).2 := by
    induction h with
    | refl => exact l
    | step _ ih => exact List.mem_append_left _ ih
  have walk (k a g) (v : Increases g) (l : a ∈ (s (g 0)).2) :
      obey test advance k a (f ∘ g) := by
    induction k generalizing a g with
    | zero => trivial
    | succ k ih =>
      refine ⟨(choose_spec (pick (s (g 0)))).2 _ l,?_⟩
      apply ih _ (tail g) (fun _ _ h => v (Nat.succ_lt_succ h))
      exact keep (show g 0+1 ≤ g (0+1) from v (Nat.lt_succ_self _))
        (List.mem_append_right _ (List.mem_map.mpr ⟨a,l,rfl⟩))
  exact ⟨f,increasesOfStep ab,fun g v a l k => walk k a g v (keep (Nat.zero_le _) l)⟩

abbrev Event := Rate → Prop
def sectionAt (P : Event) (a : Nat) : Event := fun x => P (fun i => match i with
  | 0 => a
  | j+1 => x j)
def openEvent (P : Event) := ∀ x, P x → ∃ k, ∀ y, Agree k x y → P y

inductive Plan (U : Collection) : Event → Type
  | done {P} (h : ∀ x, P x) : Plan U P
  | ask {P} (s : SetN) (u : U s) (child : ∀ a, s a → Plan U (sectionAt P a)) : Plan U P

inductive Task (U : Collection)
  | yes (P : Event) (p : Plan U P)
  | no (P : Event) (p : ¬Nonempty (Plan U P))

def request : Task U → SetN
  | .yes _ (.done _) => fun _ => True
  | .yes _ (.ask s _ _) => s
  | .no P _ => fun a => ¬Nonempty (Plan U (sectionAt P a))

def proceed : Task U → Nat → Task U
  | .yes P (.ask s t child),a =>
      if h : s a then .yes _ (child a h) else .yes P (.ask s t child)
  | .no P p,a =>
      if h : ¬Nonempty (Plan U (sectionAt P a)) then .no _ h else .no P p
  | t,_ => t

theorem large (u : Ultra U) (t : Task U) : U (request t) := by
  cases t with
  | yes P p =>
    cases p with
    | done => exact u.all (fun _ => trivial)
    | ask s a => exact a
  | no P h =>
    have w : ¬U (fun a => Nonempty (Plan U (sectionAt P a))) :=
      fun s => h ⟨.ask _ s (fun _ e => Classical.choice e)⟩
    exact u.compl w

theorem composePrefix (P : Event) (x : Rate) :
    sectionAt P (x 0) (tail x) = P x := by
  unfold sectionAt
  congr 1
  funext i;cases i <;> rfl

theorem yes {P} (p : Plan U P) {x}
    (v : ∀ k, obey request proceed k (.yes P p) x) : P x := by
  induction p generalizing x with
  | done h => exact h _
  | @ask P s t child ih =>
    have g : s (x 0) := (v 1).1
    rw [← composePrefix P x]
    apply ih _ g
    intro k
    have w := (v (k+1)).2
    rw [proceed,dite_eq_left g] at w
    exact w

theorem no {P : Event} (p : ¬Nonempty (Plan U P)) {x k}
    (v : obey request proceed k (.no P p) x) (a : ∀ y, Agree k x y → P y) : False := by
  induction k generalizing P x with
  | zero => exact p ⟨.done (fun y => a y (fun _ r => False.elim (by omega)))⟩
  | succ k ih =>
    have g : ¬Nonempty (Plan U (sectionAt P (x 0))) := v.1
    have w := v.2
    rw [proceed,dite_eq_left g] at w
    apply ih g w
    intro y r
    apply a
    rintro (_|i) l
    · rfl
    exact r _ (Nat.lt_of_succ_lt_succ l)

def same (P : Event) (f : Rate) :=
  ∀ x y, Increases x → Increases y → (P (f ∘ x) ↔ P (f ∘ y))

theorem galvin (tests : List Event) (o : ∀ P ∈ tests, openEvent P) :
    ∃ f, Increases f ∧ ∀ P ∈ tests, same P f := by
  obtain ⟨U,u,_⟩ := idempotent
  let init : Event → Task U := fun P =>
    if p : Nonempty (Plan U P) then .yes _ (Classical.choice p) else .no _ p
  obtain ⟨f,v,h⟩ := fusion u request proceed (large u) (tests.map init)
  refine ⟨f,v,?_⟩
  intro P t
  have q (x) (a : Increases x) : P (f ∘ x) ↔ Nonempty (Plan U P) := by
    have r := h x a _ (List.mem_map.mpr ⟨P,t,rfl⟩)
    by_cases b : Nonempty (Plan U P)
    · unfold init at r
      rw [dite_eq_left b] at r
      exact ⟨fun _ => b,fun _ => yes _ r⟩
    unfold init at r
    rw [dite_eq_right b] at r
    refine ⟨?_,fun a => False.elim (b a)⟩
    intro s
    obtain ⟨k,e⟩ := o P t _ s
    exact False.elim (no b (r k) e)
  exact fun x y a b => (q x a).trans (q y b).symm

end OpenSet

end
end TreeColors
